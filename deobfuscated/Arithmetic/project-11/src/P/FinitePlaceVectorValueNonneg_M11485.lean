import P.AddLePowAddSucc_M30141
import P.Kappa32_M41242
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField NumberField.mixedEmbedding

namespace FinitePlaceCoordinates

variable {K : Type} [Field K] [NumberField K]

theorem one_le_abs_discr_1 : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def number_field_real_constant_2 (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def number_field_real_constant_4 (K : Type) [Field K] [NumberField K] : ℝ :=
  (number_field_real_constant_2 K + 1) / (convexBodyLTFactor K : ℝ)

theorem minkowski_constant_eq : number_field_real_constant_2 K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [number_field_real_constant_2, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem minkowski_constant_le : number_field_real_constant_2 K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [minkowski_constant_eq]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by
      norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem number_field_constant_nonneg_2 : 0 ≤ number_field_real_constant_2 K := ENNReal.toReal_nonneg

theorem convex_body_factor_pos : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem number_field_constant_pos_2 : 0 < number_field_real_constant_4 K := by
  unfold number_field_real_constant_4
  have := convex_body_factor_pos (K := K)
  have := number_field_constant_nonneg_2 (K := K)
  positivity

theorem minkowski_constant_le_exp : number_field_real_constant_4 K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := one_le_abs_discr_1 (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := number_field_constant_nonneg_2 (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : number_field_real_constant_4 K ≤ number_field_real_constant_2 K + 1 := div_le_self (by linarith) hfac
  have h2 : number_field_real_constant_2 K + 1 ≤ 2 ^ (e + 1) * D := by
    have := minkowski_constant_le (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h_loc_809 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h_loc_809 _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc number_field_real_constant_4 K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem minkowski_bound_eq_norm_mul (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem fractional_ideal_abs_norm_pos (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem convex_body_volume_bound (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (number_field_real_constant_2 K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [minkowski_bound_eq_norm_mul, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (number_field_real_constant_2 K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := fractional_ideal_abs_norm_pos I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      number_field_real_constant_2 K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (number_field_real_constant_2 K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := number_field_constant_nonneg_2 (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem exists_small_ideal_element_1 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (number_field_real_constant_4 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := number_field_real_constant_4 K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := fractional_ideal_abs_norm_pos I
  have hK := number_field_constant_pos_2 (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have h_lt_565 : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with h_loc_19799
  have hρ : 0 < ρ := Real.rpow_pos_of_pos h_lt_565 _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h_loc_11599 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow h_lt_565.le hd
  have h_exists_120 : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (number_field_real_constant_2 K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have height_bound_prod : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        number_field_real_constant_4 K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_loc_11599, hX]
      field_simp
    rw [height_bound_prod]
    apply le_of_eq
    have := convex_body_factor_pos (K := K)
    unfold number_field_real_constant_4
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := convex_body_volume_bound I (fun w => (ρ / g w).toNNReal) h_exists_120
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem exists_small_norm_in_ideal (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ number_field_real_constant_4 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := exists_small_ideal_element_1 I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := fractional_ideal_abs_norm_pos I
  have hK := number_field_constant_pos_2 (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((number_field_real_constant_4 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem analytic_frame_of_independent_eval {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem coordinate_mem_local_span {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (analytic_frame_of_independent_eval x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem span_finset_ne_zero {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem infinite_norm_pos_1 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infiniteNorm_1 w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem infinite_norm_smul_1 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infiniteNorm_1 w (t • x) = w t * infiniteNorm_1 w x := by
  unfold infiniteNorm_1
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finite_vector_smul {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finite_place_vector_value v (t • x) = v t * finite_place_vector_value v x := by
  unfold finite_place_vector_value
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finite_place_vector_value_nonneg_1 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_vector_value v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem finite_value_le_vector_value {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finite_place_vector_value v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem finite_place_integral_le_one (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem finite_place_sum_smul_le {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finite_place_vector_value v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finite_place_vector_value v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [finite_place_vector_value_nonneg_1]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (finite_place_integral_le_one v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finite_place_vector_value v x := finite_value_le_vector_value v x j
  exact key Finset.univ

theorem finite_place_vector_has_finite_mul_support {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finite_place_vector_value v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => finite_place_vector_value v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v wed_100
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply wed_100
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact finite_value_le_vector_value v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem one_le_norm_mul_finite_product {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (finite_place_vector_has_finite_mul_support x hx) (fun v => finite_place_sum_smul_le v x c)

theorem exists_integral_scaling {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infiniteNorm_1 w x ≤ (number_field_real_constant_4 K ^ 2 * relativeLogHeight_1 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < relativeLogHeight_1 x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := span_finset_ne_zero x hx
  set weighted_projectors_mul_inverse : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set commutator_eq_generator : ℝ := (FractionalIdeal.absNorm a : ℝ) with h_arg_6550
  have h_loc_24857 : 0 < commutator_eq_generator := fractional_ideal_abs_norm_pos weighted_projectors_mul_inverse
  set P : ℝ := ∏ᶠ v : FinitePlace K, finite_place_vector_value v x with h_loc_20177
  have hP : 0 ≤ P := finprod_nonneg (fun v => finite_place_vector_value_nonneg_1 v x)
  set m : InfinitePlace K → ℝ := fun w => infiniteNorm_1 w x with h_arg_5314
  have hm : ∀ w, 0 < m w := fun w => infinite_norm_pos_1 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := number_field_constant_pos_2 (K := K)
  have h1 : 1 ≤ number_field_real_constant_4 K * commutator_eq_generator * P := by
    obtain ⟨z, hz, h_loc_8439, h_le_7404⟩ := exists_small_norm_in_ideal weighted_projectors_mul_inverse
    obtain ⟨c, rfl⟩ := (analytic_frame_of_independent_eval x z).1 hz
    exact (one_le_norm_mul_finite_product x c h_loc_8439).trans (mul_le_mul_of_nonneg_right h_le_7404 hP)
  have h_lt_117 : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK h_loc_24857).le
  have h_loc_2998 : relativeLogHeight_1 x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, exc_101, hlo_166⟩ := exists_small_ideal_element_1 weighted_projectors_mul_inverse⁻¹ m hm
  have h_loc_3586 : (FractionalIdeal.absNorm
      ((weighted_projectors_mul_inverse⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = commutator_eq_generator⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [h_loc_3586] at hlo_166
  set X := number_field_real_constant_4 K * commutator_eq_generator⁻¹ * ∏ w, m w ^ w.mult with hX
  have h_lt_565 : 0 < X := mul_pos (mul_pos hK (inv_pos.2 h_loc_24857)) hG
  have h_le_8419 : X ≤ number_field_real_constant_4 K ^ 2 * relativeLogHeight_1 x := by
    rw [h_loc_2998]
    have hinv : commutator_eq_generator⁻¹ ≤ number_field_real_constant_4 K * P := by
      rw [inv_eq_one_div, div_le_iff₀ h_loc_24857]
      calc 1 ≤ number_field_real_constant_4 K * commutator_eq_generator * P := h1
        _ = number_field_real_constant_4 K * P * commutator_eq_generator := by ring
    calc X = number_field_real_constant_4 K * (∏ w, m w ^ w.mult) * commutator_eq_generator⁻¹ := by rw [hX]; ring
      _ ≤ number_field_real_constant_4 K * (∏ w, m w ^ w.mult) * (number_field_real_constant_4            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = number_field_real_constant_4 K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((weighted_projectors_mul_inverse⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (weighted_projectors_mul_inverse : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (coordinate_mem_local_span x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, exc_101, hint, fun w => ?_, by rw [h_loc_2998]; exact mul_pos hG h_lt_117⟩
  exact (hlo_166 w).le.trans (Real.rpow_le_rpow h_lt_565.le h_le_8419 (by positivity))

end FinitePlaceCoordinates

theorem kappa_integrality : admissible_height_bound kappa36_1 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := FinitePlaceCoordinates.exists_integral_scaling x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := FinitePlaceCoordinates.number_field_real_constant_4 K with h_loc_12486
  have h_loc_8506 : 0 < κ := FinitePlaceCoordinates.number_field_constant_pos_2
  have hD1 := FinitePlaceCoordinates.one_le_abs_discr_1 (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have h_loc_8836 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    FinitePlaceCoordinates.minkowski_constant_le_exp
  have hC : ((kappa36_1 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [kappa36_1]
    push_cast
    ring
  have h_loc_17468 : κ ^ 2 ≤ Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul h_loc_8836 h_loc_8836 h_loc_8506.le (Real.exp_pos _).le
  have number_field_polynomial_4 : 1 ≤ Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [FinitePlaceCoordinates.infinite_norm_smul_1, Real.exp_add]
    have h_loc_3737 : relativeLogHeight_1 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (affineHeight_1 x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold affineHeight_1
      rw [div_eq_mul_inv]
    have h_loc_12557 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h_loc_17468 (by positivity)
        _ ≤ (Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le number_field_polynomial_4 (inv_le_one_of_one_le₀ exists_normalized_moment_derivative)
        _ = Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infiniteNorm_1 w x ≤ (κ ^ 2 * relativeLogHeight_1 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = relativeLogHeight_1 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (affineHeight_1 x) * Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq h_loc_3737) h_loc_12557 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finite_place_vector_value v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x := by
      simp_rw [FinitePlaceCoordinates.finite_vector_smul]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finite_place_vector_value v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (FinitePlaceCoordinates.finite_place_vector_has_finite_mul_support x hx)
    have hpf := prod_abs_eq_one hμ0
    have hne_106 : 0 < ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (FinitePlaceCoordinates.infinite_norm_pos_1 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finite_place_vector_value v x :=
      finprod_nonneg fun v => FinitePlaceCoordinates.finite_place_vector_value_nonneg_1 v x
    have tan_101 : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have h_loc_21200 : relativeLogHeight_1 x = (∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finite_place_vector_value v x := rfl
    have h_loc_18399 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult ≤
        κ ^ 2 * relativeLogHeight_1 x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infiniteNorm_1 w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * relativeLogHeight_1 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (FinitePlaceCoordinates.infinite_norm_pos_1 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (FinitePlaceCoordinates.infinite_norm_pos_1 w x hx).le) (hw w) _)
        _ = κ ^ 2 * relativeLogHeight_1 x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos h_loc_8506 2) hR).le Module.finrank_pos.ne']
    have h_le_6503 : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x := by
      refine le_of_mul_le_mul_right ?_ hne_106
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult
          ≤ κ ^ 2 * relativeLogHeight_1 x := h_loc_18399
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finite_place_vector_value v x) *
            ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult := by rw [h_loc_21200]; ring
    have hE : Real.exp (-((kappa36_1 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((kappa36_1 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_loc_17468 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((kappa36_1 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((kappa36_1 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((kappa36_1 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finite_place_vector_value v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_6503 tan_101) (Real.exp_pos _).le
      _ = (Real.exp (-((kappa36_1 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finite_place_vector_value v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finite_place_vector_value v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 tan_101)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x := by ring

end ExplicitBounds_1.EffectiveSubspace_1
