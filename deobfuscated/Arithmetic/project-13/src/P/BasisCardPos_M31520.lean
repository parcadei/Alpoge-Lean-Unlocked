import P.DistLeOfRareResidueError_M31223
import P.MapBlockDiagonalProduct_M17221

noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

private def basis_expansion_matrix {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem restrict_scalars_rational_matrix {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    exists_lift_of_reduction b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  ProjectiveMatrix.restrict_scalars_matrix_map b t

private theorem block_diagonal_matrix_map {M : Fin_101.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (int_102.Sub.wei_100 fun _ : J => B).exi_108 (Matrix.blockDiagonal fun _ : J => t) = int_102.Sub.wei_100 fun _ : J =>
        B.exi_108 t :=
  int_102.Sub.ext fun x => by simp only [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_weighted_product_iff, ProjectiveMatrix.block_diagonal_action_apply]

namespace NumberFieldScalarExtension
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω)

private theorem basis_card_pos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem embedded_submodule_le_iff {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : Fin_101.eta_100 (S ⊓ T) = Fin_101.eta_100 S := by
    have h3 := congrArg Fin_101.eta_100 h1
    rw [E.st.eta_100, E.st.eta_100] at h3
    exact mul_left_cancel₀ basis_card_pos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (Fin_101.subspace_measure_strict_mono hlt).ne h2)

private theorem emi_100 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.embedded_submodule_le_iff.1 h.le) (E.embedded_submodule_le_iff.1 h.ge)

private theorem ext_bot {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.emi_100 (by rw [map_bot (E.st.e ι), E.ext_of_sum_coordinates]; exact int_102.Sub.weighted_product_bot)

private theorem exists_extension_infinite_place {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.emi_100 (by rw [map_inf (E.st.e ι), E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates]; exact int_102.Sub.weighted_product_inf
                      (fun _ => U) fun _ => V)

private theorem ext_sup_1 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.emi_100 (by rw [map_sup (E.st.e ι), E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates]; exact int_102.Sub.weighted_product_sup
                      (fun _ => U) fun _ => V)

private theorem ext_map_witt_lift {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.emi_100 (by rw [E.st.map, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, restrict_scalars_rational_matrix, ProjectiveMatrix.map_block_diagonal_product])

private theorem scalar_extension_matrix_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.exi_108 t) = (E.ext κ U).exi_108 (t.map (algebraMap ℚ 𝔽)) :=
  E.emi_100 (by rw [E.st.comap, E.ext_of_sum_coordinates, E.ext_of_sum_coordinates, restrict_scalars_rational_matrix, block_diagonal_matrix_map])

private theorem eventually_bounded_ratio_multiplier_1 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : Fin_101.eta_100 (E.ext ι U) =
    Fin_101.eta_100 U := by
  have h := E.st.eta_100 (E.ext ι U)
  rw [E.ext_of_sum_coordinates, Fin_101.product_dimension_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ basis_card_pos.ne' h).symm

private theorem ext_preserves_product_indicator {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    Con_101.is_term_conditional_prod (E.ext ι U) (E.ext ι V) = Con_101.is_term_conditional_prod U V := by
  rw [Con_101.is_term_conditional_prod, Con_101.is_term_conditional_prod, ← E.ext_sup_1, ← E.exists_extension_infinite_place, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier,
      Fin_101.val_eq_ratio_multiplier,
    Fin_101.val_eq_ratio_multiplier, E.eventually_bounded_ratio_multiplier_1, E.eventually_bounded_ratio_multiplier_1]

private theorem map_scalar_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul, one_matrix_action]
  exact S.1.smul_mem c hx

private theorem sum_basis_repr_one_mul {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem extension_map_basis_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (basis_expansion_matrix E.b ι) = S := by
  refine E.emi_100 ?_
  rw [E.st.map, E.ext_of_sum_coordinates]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, wed_100, rfl⟩
    have key : Ari_102.arithmeticAction_1 A.M.W (exists_lift_of_reduction E.b (basis_expansion_matrix E.b ι)) v =
        ∑ m, Ari_102.arithmeticAction_1 A.M.W (exists_lift_of_reduction E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [binary_map_apply_eq_sum, Finset.sum_apply, exists_lift_of_reduction, basis_expansion_matrix, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (exists_lift_of_reduction E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.map_scalar_matrix_le _ S)
    exact hle ⟨_, int_102.Sub.mem_weighted_product_iff.1 wed_100 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, int_102.Sub.mem_weighted_product_iff.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [binary_map_apply_eq_sum, exists_lift_of_reduction, basis_expansion_matrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_basis_repr_one_mul, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem generated_sublattice_restrict_scalars {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : int_102.GeneratedSublattice E.B.arithmetic_bounds_of_common_scale ι S) :
    int_102.GeneratedSublattice A.arithmetic_bounds_of_common_scale (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.ext_of_sum_coordinates]
    exact int_102.GeneratedSublattice.wei_100 fun _ => int_102.GeneratedSublattice.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem generated_sublattice_ext {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : int_102.GeneratedSublattice A.arithmetic_bounds_of_common_scale ι U) :
    int_102.GeneratedSublattice E.B.arithmetic_bounds_of_common_scale ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact int_102.GeneratedSublattice.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.ext_bot]; exact int_102.GeneratedSublattice.bot _
  | inf _ _ a b => rw [E.exists_extension_infinite_place]; exact a.inf b
  | sup _ _ a b => rw [E.ext_sup_1]; exact a.sup b
  | map t _ a => rw [E.ext_map_witt_lift]; exact a.map _
  | comap t _ a => rw [E.scalar_extension_matrix_map]; exact a.comap _

private theorem exists_controlled_lattice_approximation {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', int_102.GeneratedSublattice E.B.arithmetic_bounds_of_common_scale ι S' ∧ Con_101.is_term_conditional_prod S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (basis_expansion_matrix E.b ι), (E.generated_sublattice_ext hY).map _, ?_⟩
  calc Con_101.is_term_conditional_prod S ((E.ext _ Y).map (basis_expansion_matrix E.b ι))
      = Con_101.is_term_conditional_prod ((E.ext _ (E.st.e ι S)).map (basis_expansion_matrix E.b ι))
          ((E.ext _ Y).map (basis_expansion_matrix E.b ι)) := by
        rw [E.extension_map_basis_expansion]
    _ ≤ Con_101.is_term_conditional_prod (E.ext _ (E.st.e ι S)) (E.ext _ Y) := Fin_101.controlled_product_with_indicator_map_le_1 _ _ _
    _ = Con_101.is_term_conditional_prod (E.st.e ι S) Y := E.ext_preserves_product_indicator _ _
    _ < ε := hd

end NumberFieldScalarExtension

theorem prime_matrix_theorem : number_field_prime_bounds := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.generated_sublattice_restrict_scalars h, fun _ _ _ h => E.generated_sublattice_ext h, fun _ _ S ε hε =>
      E.exists_controlled_lattice_approximation S ε hε⟩

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1
open NumberField Module NumberField.mixedEmbedding translated_modular_norm
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma fractional_ideal_minkowski_bound (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def number_field_real_constant (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma one_le_field_constant : 1 ≤ number_field_real_constant 𝔽 := by
  unfold number_field_real_constant
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma absolute_norm_at_least_one {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma embedding_norm_root_bound {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (number_field_real_constant 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with h_loc_22791
  have hN : 1 ≤ N := absolute_norm_at_least_one hx
  set M := number_field_real_constant 𝔽
  have hM : 1 ≤ M := one_le_field_constant
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with h_arg_10601
  have exc_101 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [h_arg_10601, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, h_loc_22791]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [fractional_ideal_minkowski_bound, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow exc_101, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ exc_101] at this
    exact this.le

private lemma log_character_pow (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, log_character_pow χ hmul ha k]
      push_cast
      ring

private lemma rational_weight_eq_log_abs {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : derivation_finset_prod q = Real.log |(q : ℝ)| := by
  rw [derivation_finset_prod, max_eq_right hq]

private lemma log_character_le_log_norm (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (noe_100 : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * lie_hom_of_commutator a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * log_residue_norm a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := absolute_norm_at_least_one ha
  set M := number_field_real_constant 𝔽
  have hM : 1 ≤ M := one_le_field_constant
  have exh_100 : log_residue_norm a = Real.log N / d := by
    rw [log_residue_norm, rational_weight_eq_log_abs hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := embedding_norm_root_bound (pow_ne_zero k ha)
    have h_loc_8439 : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) h_loc_8439, log_character_pow χ hmul ha k]
      linarith [(noe_100 z h_loc_8439).1]
    have h_loc_15795 : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [h_loc_15795] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have bounded_field_representation_one : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : lie_hom_of_commutator y ≤ (Real.log M + k * Real.log N) / d := by
      rw [lie_hom_of_commutator]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le bounded_field_representation_one hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (noe_100 y hy0).2
    have h4 : c * lie_hom_of_commutator y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [exh_100]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem ring_of_integers_field_theorem : character_eq_mul_log_residue_norm := by
  intro 𝔽 _ _ χ c C hc hmul noe_100 hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have form_nonneg_of_mem : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := absolute_norm_at_least_one ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have h_loc_9470 : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact form_nonneg_of_mem hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos h_loc_9470).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ form_nonneg_of_mem h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha analytic_polynomial_condition_of_special_linear, ← hb, hint n form_nonneg_of_mem, rational_weight_eq_log_abs hN]
  have h_loc_10480 := log_character_le_log_norm χ c C hc hmul noe_100 analytic_polynomial_condition_of_special_linear
  have h_le_4263 := log_character_le_log_norm χ c C hc hmul noe_100 ha
  have hlb : log_residue_norm b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [log_residue_norm, hnb, rational_weight_eq_log_abs (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : log_residue_norm a = Real.log |(n : ℝ)| / d := by
    rw [log_residue_norm, ← hn, rational_weight_eq_log_abs hN]
  rw [hlb] at h_loc_10480
  rw [hla] at h_le_4263 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast h_loc_9470
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h_loc_10480
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm h_le_4263
  linarith

end w_arith.AllDegreesForm_1
