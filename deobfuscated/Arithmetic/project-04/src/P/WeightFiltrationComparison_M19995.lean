import P.SubspaceClosedUnderScalarProduct_M66377

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 Filter

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem derivation_preserves_ideal_chart {b : Fin (Y.M + 1)} {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K} :
    w ∈ chart_submodule_1 Y b J ↔ (∀ a ∈ Y.exists_chart_for_parameter_fiber b, w.1 a ∈ Y.exists_chart_for_parameter_fiber b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b :=
  Iff.rfl

theorem mem_dual_chart_iff {b : Fin (Y.M + 1)} {N : Submodule (Y.exists_chart_for_parameter_fiber b) (polynomial_data_5 k K)}
    {ω : Module.Dual K (polynomial_data_5 k K)} : ω ∈ polynomial_dual_submodule Y b N ↔ ∀ w ∈ N, ω w ∈ Y.exists_chart_for_parameter_fiber b :=
  Iff.rfl

theorem polynomial_value_smul (c : K) (w : polynomial_data_5 k K) (y : K) : polynomial_value_at (c • w) y = c * polynomial_value_at w y := by
  simp only [polynomial_value_at, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  ring

theorem span_scaled_chart {W : Type} [AddCommGroup W] [Module K W] (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1))
    (E t : ℕ) {R : ℕ} (f : Fin R → W) :
    Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i) =
      Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun j : Fin (R * (Y.M + 1)) =>
        (Y.x b ^ (E + t))⁻¹ •
          (Y.x (finProdFinEquiv.symm j).2 ^ t • f (finProdFinEquiv.symm j).1)) := by
  have hb := Y.x_ne b
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i, b), ?_⟩
    simp only [Equiv.symm_apply_apply, smul_smul]
    congr 1
    rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hb), mul_one]
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : (Y.x (finProdFinEquiv.symm j).2 / Y.x b) ^ t ∈ Y.exists_chart_for_parameter_fiber b :=
      pow_mem (div_coordinate_mem_chart_1 Y b _) t
    have := Submodule.smul_mem (Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun i => (Y.x b ^ E)⁻¹ • f i))
      (⟨_, hmem⟩ : Y.exists_chart_for_parameter_fiber b) (Submodule.subset_span ⟨(finProdFinEquiv.symm j).1, rfl⟩)
    rw [SetLike.mem_coe]
    convert this using 1
    rw [Subalgebra.smul_def]
    simp only [smul_smul]
    congr 1
    rw [div_pow, pow_add, mul_inv, div_eq_mul_inv]
    ring

theorem zero_one_mem_chart_submodule (b : Fin (Y.M + 1)) (J : Submodule (Y.exists_chart_for_parameter_fiber b) K) :
    ((0, 1) : polynomial_data_5 k K) ∈ chart_submodule_1 Y b J := by
  refine derivation_preserves_ideal_chart.2 ⟨fun a _ => ?_, fun h _ => ?_, ?_⟩
  · simp
  · simp
  · simp

theorem normalized_value_mem_chart {b : Fin (Y.M + 1)} {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K}
    (hw : w ∈ chart_submodule_1 Y b J) (l : Fin (Y.M + 1)) : polynomial_value_at w (Y.x l) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b := by
  obtain ⟨h1, -, h3⟩ := derivation_preserves_ideal_chart.1 hw
  have hb := Y.x_ne b
  have key : w.1 (Y.x l) = w.1 (Y.x l / Y.x b * Y.x b) := by rw [div_mul_cancel₀ _ hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at key
  have : polynomial_value_at w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [polynomial_value_at, key]
    field_simp
    ring
  rw [this]
  exact add_mem (h1 _ (div_coordinate_mem_chart_1 Y b l)) (mul_mem (div_coordinate_mem_chart_1 Y b l) h3)

theorem chart_polynomial_span_subset_chart (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) {h : K}
    (hh : h ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b) : h ∈ Y.exists_chart_for_parameter_fiber b := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact projective_chart_value_fiber hS.homogeneous (hS.indicator_transform_mono b) l
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem a.2 hx

theorem chart_mul_mem {b : Fin (Y.M + 1)} {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {a h : K}
    (ha : a ∈ Y.exists_chart_for_parameter_fiber b) (hh : h ∈ J) : a * h ∈ J := by
  simpa [Subalgebra.smul_def] using J.smul_mem ⟨a, ha⟩ hh

theorem derivation_pow_eq_mul_log_deriv (D : Derivation k K K) {y : K} (hy : y ≠ 0) (m : ℕ) :
    D (y ^ m) = (m : K) * y ^ m * (D y / y) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem normalized_derivation_mem_chart {b : Fin (Y.M + 1)} {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K} {E : ℕ}
    (hw : (Y.x b ^ E)⁻¹ • w ∈ chart_submodule_1 Y b J) {h : K} (hh : h ∈ J) (D : ℕ) :
    (w.1 (h * Y.x b ^ D) + (D : K) * w.2 * (h * Y.x b ^ D)) / Y.x b ^ (E + D) ∈ J := by
  obtain ⟨-, h2, h3⟩ := derivation_preserves_ideal_chart.1 hw
  have hb := Y.x_ne b
  have hmem := add_mem (h2 h hh) (nsmul_mem (chart_mul_mem h3 hh) D)
  convert hmem using 1
  rw [nsmul_eq_mul, Derivation.leibniz, derivation_pow_eq_mul_log_deriv _ hb]
  simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem derivation_aeval_eq_sum_pderiv {N : ℕ} (x : Fin N → K) (D : Derivation k K K) (F : MvPolynomial (Fin N) k) :
    D (aeval x F) = ∑ j, aeval x (pderiv j F) * D (x j) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hs : ∀ j, aeval x (pderiv j (p * X i)) =
        aeval x (pderiv j p) * x i + if j = i then aeval x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hji : j = i
      · subst hji
        simp
        ring
      · simp [hji, Ne.symm hji, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp_rw [hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem homogeneous_weighted_euler_identity {N : ℕ} (x : Fin N → K) (w : polynomial_data_5 k K) {F : MvPolynomial (Fin N) k}
    {D : ℕ} (hF : F.IsHomogeneous D) :
    ∑ j, polynomial_value_at w (x j) * aeval x (pderiv j F) = w.1 (aeval x F) + (D : K) * w.2 * aeval x F := by
  have he := congrArg (aeval x) hF.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul, map_natCast] at he
  rw [derivation_aeval_eq_sum_pderiv, show (D : K) * w.2 * aeval x F = w.2 * ((D : K) * aeval x F) by ring, ← he,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [polynomial_value_at]
  ring

theorem exists_homogeneous_eval_mul_pow (hF : homogeneous_expansion_after_coordinate_mul) (Y : ProjectiveImageCriterion k K) (e : ℕ) {w : K}
    (hw : ∀ b, w / Y.x b ^ e ∈ Y.exists_chart_for_parameter_fiber b) :
    ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k, F.IsHomogeneous (e + t) ∧
      aeval Y.x F = Y.x c ^ t * w := by
  have := hF k K Y 1 0 e (fun _ => 1) w fun b => by
    have hm := Submodule.smul_mem (Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun _ : Fin 1 =>
      (1 : K) / Y.x b ^ 0)) (⟨_, hw b⟩ : Y.exists_chart_for_parameter_fiber b) (Submodule.subset_span ⟨0, rfl⟩)
    convert hm using 1
    simp [Subalgebra.smul_def]
  filter_upwards [this] with t ht c
  obtain ⟨A, hA, hAx⟩ := ht c
  exact ⟨A 0, hA 0, by simpa using hAx.symm⟩

theorem is_homogeneous_of_degree_eq_1 {N : ℕ} {F : MvPolynomial (Fin N) k} {a c : ℕ} (h : a = c)
    (hF : F.IsHomogeneous a) : F.IsHomogeneous c :=
  h ▸ hF

theorem weight_filtration_comparison [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (hT : height_comparison_condition)
    (hF : homogeneous_expansion_after_coordinate_mul) : Nonempty (PrimitiveElementDerivationData Y₀ Y g d b₀) := by
  classical
  obtain ⟨R, decode_assignment, ν, hν⟩ := hT k K (polynomial_data_5 k K) Y (fun b => chart_submodule Y₀ Y g d b₀ b)
    (fun b => chart_module_fg b) (exists_pow_smul_mem_chart hS)
  obtain ⟨P, E2, ω, hω⟩ := hT k K (Module.Dual K (polynomial_data_5 k K)) Y
    (fun b => formsOn_1 Y₀ Y g d b₀ b) (fun b => chart_forms_fg hS b) (exists_pow_smul_mem_chart_forms hS)
  obtain ⟨S, indexed_polynomial_row, β, hβ⟩ := hT k K K Y (fun b => chart_polynomial_span Y₀ Y g d (b₀ b) b)
    (fun b => chart_polynomial_span_fg b) (exists_pow_smul_mem_chart_span hS)
  have h_mem_876 : ∀ b i, (Y.x b ^ decode_assignment)⁻¹ • ν i ∈ chart_submodule Y₀ Y g d b₀ b := fun b i => by
    rw [hν b]
    exact Submodule.subset_span ⟨i, rfl⟩
  have h_mem_2152 : ∀ b a, (Y.x b ^ E2)⁻¹ • ω a ∈ formsOn_1 Y₀ Y g d b₀ b := fun b a => by
    rw [hω b]
    exact Submodule.subset_span ⟨a, rfl⟩
  have h_mem_307 : ∀ b l, (Y.x b ^ indexed_polynomial_row)⁻¹ • β l ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b := fun b l => by
    rw [hβ b]
    exact Submodule.subset_span ⟨l, rfl⟩
  have h_cont_80 : ∀ i l b, polynomial_value_at (ν i) (Y.x l) / Y.x b ^ (decode_assignment + 1) ∈ Y.exists_chart_for_parameter_fiber b := fun i l b => by
    have := normalized_value_mem_chart (h_mem_876 b i) l
    rw [polynomial_value_smul] at this
    convert this using 1
    have := Y.x_ne b
    rw [pow_succ]
    field_simp
  have h_cont_15 : ∀ i a b, ω a (ν i) / Y.x b ^ (decode_assignment + E2) ∈ Y.exists_chart_for_parameter_fiber b := fun i a b => by
    have := (mem_dual_chart_iff.1 (h_mem_2152 b a)) _ (h_mem_876 b i)
    convert this using 1
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    have := Y.x_ne b
    rw [pow_add]
    field_simp
  have huc : ∀ a b, ω a (0, 1) / Y.x b ^ E2 ∈ Y.exists_chart_for_parameter_fiber b := fun a b => by
    have := (mem_dual_chart_iff.1 (h_mem_2152 b a)) _ (zero_one_mem_chart_submodule b _)
    convert this using 1
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div]
  have h_le_8613 : ∀ l b, β l / Y.x b ^ indexed_polynomial_row ∈ Y.exists_chart_for_parameter_fiber b := fun l b => by
    have := chart_polynomial_span_subset_chart hS b (h_mem_307 b l)
    rwa [smul_eq_mul, inv_mul_eq_div] at this
  have hu : ∀ a, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (E2 + t) ∧ aeval Y.x F = Y.x c ^ t * ω a (0, 1) :=
    fun a => exists_homogeneous_eval_mul_pow hF Y E2 (huc a)
  have hB : ∀ l, ∀ᶠ t in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (indexed_polynomial_row + t) ∧ aeval Y.x F = Y.x c ^ t * β l :=
    fun l => exists_homogeneous_eval_mul_pow hF Y indexed_polynomial_row (h_le_8613 l)
  obtain ⟨t, mem_base_of_mem_dvr_localizations, hut, hBt⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_all.2 hu).and (eventually_all.2 hB))).exists
  choose U h_le_3004 h_loc_6472 using hut
  choose ProductCoordinateModel h_ne_zero_85 h_loc_12674 using hBt
  let exists_nonarchimedean_approximation : Fin R → Fin S → Fin (Y.M + 1) → K := fun i l c' =>
    (ν i).1 (Y.x c' ^ t * β l) + ((indexed_polynomial_row + t : ℕ) : K) * (ν i).2 * (Y.x c' ^ t * β l)
  have hwk : ∀ i l c' b, exists_nonarchimedean_approximation i l c' / Y.x b ^ (indexed_polynomial_row + (decode_assignment + t)) ∈
      Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range fun l' => β l' / Y.x b ^ indexed_polynomial_row) := fun i l c' b => by
    have hh : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ indexed_polynomial_row)⁻¹ • β l) ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b :=
      chart_mul_mem (pow_mem (div_coordinate_mem_chart_1 Y b c') t) (h_mem_307 b l)
    have := normalized_derivation_mem_chart (h_mem_876 b i) hh (indexed_polynomial_row + t)
    have e1 : (Y.x c' / Y.x b) ^ t * ((Y.x b ^ indexed_polynomial_row)⁻¹ • β l) * Y.x b ^ (indexed_polynomial_row + t) =
        Y.x c' ^ t * β l := by
      have := Y.x_ne b
      rw [smul_eq_mul, div_pow, pow_add]
      field_simp
    rw [e1, show decode_assignment + (indexed_polynomial_row + t) = indexed_polynomial_row + (decode_assignment + t) by omega, hβ b] at this
    have h_loc_4613 : (Set.range fun l' => β l' / Y.x b ^ indexed_polynomial_row) =
        Set.range fun l' => (Y.x b ^ indexed_polynomial_row)⁻¹ • β l' := by
      congr 1
      funext l'
      rw [smul_eq_mul, inv_mul_eq_div]
    rw [h_loc_4613]
    exact this
  have hK : ∀ i l c', ∀ᶠ T in atTop, ∀ c, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
      (∀ l', (A l').IsHomogeneous (decode_assignment + t + T)) ∧
        Y.x c ^ T * exists_nonarchimedean_approximation i l c' = ∑ l', aeval Y.x (A l') * β l' :=
    fun i l c' => hF k K Y S indexed_polynomial_row (decode_assignment + t) β (exists_nonarchimedean_approximation i l c') (hwk i l c')
  have hσ : ∀ i l, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (decode_assignment + 1 + (T + t)) ∧
        aeval Y.x F = Y.x c ^ (T + t) * polynomial_value_at (ν i) (Y.x l) :=
    fun i l => (tendsto_add_atTop_nat t).eventually (exists_homogeneous_eval_mul_pow hF Y (decode_assignment + 1) (h_cont_80 i l))
  have hθ : ∀ i a, ∀ᶠ T in atTop, ∀ c, ∃ F : MvPolynomial (Fin (Y.M + 1)) k,
      F.IsHomogeneous (decode_assignment + E2 + (T + t)) ∧ aeval Y.x F = Y.x c ^ (T + t) * ω a (ν i) :=
    fun i a => (tendsto_add_atTop_nat t).eventually (exists_homogeneous_eval_mul_pow hF Y (decode_assignment + E2) (h_cont_15 i a))
  obtain ⟨T, h_loc_23734, h_mem_1135, h_le_363⟩ := ((eventually_all.2 fun i => eventually_all.2 (hσ i)).and
    ((eventually_all.2 fun i => eventually_all.2 (hθ i)).and
      (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 (hK i l)))).exists
  choose Adj_101 h_arg_6020 h_arg_424 using h_loc_23734
  choose EvenAutomorphicFunctionConditions h_arg_6141 h_arg_12773 using h_mem_1135
  choose Af h_arg_13990 h_arg_6668 using h_le_363
  have hkv : ∀ i m c' c, aeval Y.x (∑ sec_103, Adj_101 i sec_103 c * pderiv sec_103 (ProductCoordinateModel m c')) =
      Y.x c ^ t * ∑ l'', aeval Y.x (Af i m c' c l'') * β l'' := by
    intro i m c' c
    rw [map_sum]
    simp_rw [map_mul, h_arg_424, mul_assoc, ← Finset.mul_sum]
    rw [homogeneous_weighted_euler_identity Y.x (ν i) (h_ne_zero_85 m c'), h_loc_12674, ← h_arg_6668 i m c' c]
    simp only [exists_nonarchimedean_approximation]
    ring
  refine ⟨{
    R := R * (Y.M + 1), P := P * (Y.M + 1), S := S * (Y.M + 1)
    e := decode_assignment + (T + t) + 1, kf := E2 + (t - 1), eB := indexed_polynomial_row + t
    ν := fun j => Y.x (finProdFinEquiv.symm j).2 ^ (T + t) • ν (finProdFinEquiv.symm j).1
    ω := fun a => Y.x (finProdFinEquiv.symm a).2 ^ t • ω (finProdFinEquiv.symm a).1
    β := fun l => Y.x (finProdFinEquiv.symm l).2 ^ t • β (finProdFinEquiv.symm l).1
    σ := fun j l => Adj_101 (finProdFinEquiv.symm j).1 l (finProdFinEquiv.symm j).2
    θ := fun j a => X (finProdFinEquiv.symm a).2 ^ t *
      EvenAutomorphicFunctionConditions (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).2
    u := fun a => U (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    B := fun l => ProductCoordinateModel (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    one_le_exponent := by omega
    arithmetic_bound_1 := by omega
    indexed_polynomial_eq := fun j l => is_homogeneous_of_degree_eq_1 (by omega) (h_arg_6020 _ _ _)
    homogeneous_mul_x_pow_identity := fun j a => is_homogeneous_of_degree_eq_1 (by omega) ((isHomogeneous_X_pow _ t).mul (h_arg_6141 _ _ _))
    homogeneous_degree_identity := fun a => is_homogeneous_of_degree_eq_1 (by omega) (h_le_3004 _ _)
    nonzero_family := fun l => h_ne_zero_85 _ _
    coefficient_eq := fun j l => by rw [h_arg_424, polynomial_value_smul]
    indexed_row_identity := fun j a => by
      simp only [map_mul, map_pow, aeval_X, h_arg_12773, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    valuation_one_sub_mul_eq_one := fun a => by simp only [h_loc_6472, LinearMap.smul_apply, smul_eq_mul]
    scalar_action_eq_mul := fun l => by rw [h_loc_12674, smul_eq_mul]
    pointwise_bound := fun b => (hν b).trans (by
      rw [Nat.add_sub_cancel]; exact span_scaled_chart Y b decode_assignment (T + t) ν)
    omega_comparison := fun b => (hω b).trans (by
      rw [show E2 + (t - 1) + 1 = E2 + t by omega]; exact span_scaled_chart Y b E2 t ω)
    polynomial_row_bound := fun b => (hβ b).trans (span_scaled_chart Y b indexed_polynomial_row t β)
    the_104 := fun j l => ?_ }⟩
  refine ⟨fun l' => if (finProdFinEquiv.symm l').2 = (finProdFinEquiv.symm j).2 then
      Af (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
        (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm l').1 else 0, fun l' => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact is_homogeneous_of_degree_eq_1 (by omega) (h_arg_13990 _ _ _ _ _)
    · exact isHomogeneous_zero _ _ _
  · rw [hkv, map_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul, apply_ite (aeval Y.x), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, h_loc_12674]
    ring

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
