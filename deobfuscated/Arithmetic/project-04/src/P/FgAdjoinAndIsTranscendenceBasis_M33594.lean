import P.WittCoordinateLift_M15399
import P.ContDiffAtComplexLinearApply_M26042
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem DerivationEmbeddingInvariance.aeval_mem_of_coeff_mem {ι : Type} (K : IntermediateField ℚ base_field) (P : MvPolynomial ι base_field)
    (y : ι → base_field) (hP : ∀ α, P.coeff α ∈ K) (hy : ∀ i, y i ∈ K) : aeval y P ∈ K := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hP d) (prod_mem fun i _ => pow_mem (hy i) _)

theorem DerivationEmbeddingInvariance.exists_field_of_definition_1 (S : DerivationEmbeddingInvariance base_field) (x : S.ι → base_field) : ∃ K : IntermediateField ℚ base_field, FiniteDimensional ℚ K ∧
    (∀ n i, S.cont_diff_at_complex_linear_apply^[n] x i ∈ K) ∧ (∀ i α, (S.F i).coeff α ∈ K) ∧
    ∃ s : Finset S.R, Ideal.span (s : Set S.R) = S.I ∧ ∀ P ∈ s, ∀ α, P.coeff α ∈ K := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian S.I : S.I.FG)
  set T : Set base_field := (Set.range x ∪ ⋃ i, ((S.F i).coeffs : Set base_field)) ∪ ⋃ P ∈ s, (P.coeffs : Set base_field)
  have hfin : T.Finite := ((Set.finite_range x).union (Set.finite_iUnion fun i => (S.F i).coeffs.finite_toSet)).union
    (s.finite_toSet.biUnion fun P _ => P.coeffs.finite_toSet)
  have : Finite T := hfin.to_subtype
  have hcoeff : ∀ P : S.R, (P.coeffs : Set base_field) ⊆ T → ∀ α, P.coeff α ∈ adjoin ℚ T := by
    intro P hP α
    by_cases h : P.coeff α = 0
    · rw [h]; exact zero_mem _
    · exact subset_adjoin ℚ T (hP (P.coeff_mem_coeffs α h))
  have hF : ∀ i α, (S.F i).coeff α ∈ adjoin ℚ T := fun i => hcoeff _ fun a ha =>
    Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩))
  refine ⟨adjoin ℚ T, finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral,
    ?_, hF, s, hs, fun P hP => hcoeff _ fun a ha => Set.mem_union_right _ (Set.mem_biUnion hP ha)⟩
  intro n
  induction n with
  | zero => exact fun i => subset_adjoin ℚ T (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact DerivationEmbeddingInvariance.aeval_mem_of_coeff_mem _ _ _ (hF i) ih
theorem DerivationEmbeddingInvariance.eventually_height_discrepancy_bounded (S : DerivationEmbeddingInvariance base_field) (σ : RationalUltrascale) (y : σ.I → S.ι → base_field) (h_loc_8275 : ∀ i, S.power_series_evaluation_condition (y i))
    (hy0 : ∀ i, y i ≠ 0) : ∃ C : ℝ, ∀ᶠ i in (σ.U : Filter σ.I), |affineHeight_1 (S.cont_diff_at_complex_linear_apply (y i)) - S.d * affineHeight_1 (y i)| ≤ C := by
  let Y : S.ι → σ.Q := fun j => ((fun i => y i j : σ.I → base_field) : σ.Q)
  have h_loc_9849 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (Y j) i) = y i := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.eventually_rep_mk_eq (fun i => y i j)] with i hi
    funext j
    exact hi j
  have house_zero_2 : ∀ a : σ.Q, (∀ᶠ i in (σ.U : Filter σ.I), σ.rep a i = 0) → a = 0 := by
    intro a ha
    obtain ⟨i, hi, h⟩ := (ha.and (σ.representative_ring_identities a 0 0 0)).exists
    exact h.2.2.2.2.2.1 hi
  have h_mem_1067 : S.power_series_evaluation_condition Y := by
    intro P hP
    refine RingHom.mem_ker.2 (house_zero_2 _ ?_)
    filter_upwards [σ.exists_submodule_model_bound Y P, h_loc_9849] with i hi hi'
    rw [hi, hi']
    exact RingHom.mem_ker.1 (h_loc_8275 i hP)
  have h_loc_22267 : ∀ᶠ i in (σ.U : Filter σ.I), (fun j => σ.rep (S.cont_diff_at_complex_linear_apply Y j) i) = S.cont_diff_at_complex_linear_apply (y i) := by
    filter_upwards [Filter.eventually_all.2 fun j => σ.exists_submodule_model_bound Y (S.F j), h_loc_9849] with i hi hi'
    funext j
    rw [show S.cont_diff_at_complex_linear_apply Y j = aeval Y (S.F j) from rfl, hi j, hi']
    rfl
  have hY : Y ≠ 0 := by
    intro h
    obtain ⟨i, hi, hi'⟩ := ((Filter.eventually_all.2 fun j => (σ.representative_ring_identities (Y j) 0 0 0)).and h_loc_9849).exists
    apply hy0 i
    rw [← hi']
    funext j
    exact (hi j).2.2.2.2.2.2 (congrFun h j)
  have wed_100 := fun (O : ValuationSubring σ.Q) (hO : Over base_field O) => DerivationEmbeddingInvariance.exists_lift_preserving_sup_valuation S h_mem_1067 O hO
  have hA : S.cont_diff_at_complex_linear_apply Y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, Y j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hY (funext hc)
    have hO : Over base_field (⊤ : ValuationSubring σ.Q) := fun _ => trivial
    have h1 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≤ sup_coordinate_valuation ⊤ Y :=
      Finset.le_sup (f := fun i => (⊤ : ValuationSubring σ.Q).valuation (Y i)) (Finset.mem_univ j)
    have h2 : sup_coordinate_valuation ⊤ (S.cont_diff_at_complex_linear_apply Y) ≤ 0 := Finset.sup_le fun i _ => by simp [h]
    rw [(wed_100 ⊤ hO).1] at h2
    have h3 : (⊤ : ValuationSubring σ.Q).valuation (Y j) ≠ 0 := by simpa using hj
    have h4 : sup_coordinate_valuation ⊤ Y ≠ 0 := fun h0 => h3 (le_antisymm (h0 ▸ h1) zero_le)
    exact pow_ne_zero _ h4 (le_antisymm h2 zero_le)
  obtain ⟨C₁, h₁⟩ := σ.exists_eventual_valuation_bound (S.cont_diff_at_complex_linear_apply Y) Y hA 1 S.d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (wed_100 O hO).1]
  obtain ⟨C₂, h₂⟩ := σ.exists_eventual_valuation_bound Y (S.cont_diff_at_complex_linear_apply Y) hY S.d 1 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, (wed_100 O hO).1]
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂, h_loc_9849, h_loc_22267] with i h₁ h₂ hY' hA'
  rw [hY', hA'] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

theorem DerivationEmbeddingInvariance.affine_height_error_le (S : DerivationEmbeddingInvariance base_field) : ∃ C : ℝ, ∀ y, S.power_series_evaluation_condition y → |affineHeight_1 (S.cont_diff_at_complex_linear_apply y) - S.d * affineHeight_1 y| ≤ C := by
  set K₀ : ℝ := |affineHeight_1 (S.cont_diff_at_complex_linear_apply (0 : S.ι → base_field)) - S.d * affineHeight_1 (0 : S.ι → base_field)|
  by_contra eva_108
  push Not at eva_108
  choose y h_loc_8275 hy using fun n : ℕ => eva_108 (max (n : ℝ) K₀)
  have hy0 : ∀ n, y n ≠ 0 := by
    intro n h
    have := hy n
    rw [h] at this
    exact absurd this (not_lt.2 (le_max_right _ _))
  have tendsto_div_zero_of_mul_lt_denominator : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  obtain ⟨C, hC⟩ := DerivationEmbeddingInvariance.eventually_height_discrepancy_bounded S ⟨ℕ, hyperfilter ℕ, fun n => n, tendsto_div_zero_of_mul_lt_denominator⟩ y h_loc_8275 hy0
  obtain ⟨n, hn, hn'⟩ := (hC.and (tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop C)).exists
  linarith [hy n, le_max_left (n : ℝ) K₀]
theorem DerivationEmbeddingInvariance.theta_map_zero (S : DerivationEmbeddingInvariance base_field) : S.cont_diff_at_complex_linear_apply (0 : S.ι → base_field) = 0 := by
  funext i
  have hd : S.d ≠ 0 := by have := S.two_le; omega
  change aeval (0 : S.ι → base_field) (S.F i) = 0
  rw [aeval_zero, constantCoeff_eq, (S.induced_element_map i).coeff_eq_zero (by simpa using hd.symm),
    map_zero]

theorem DerivationEmbeddingInvariance.dense_aeval_ne_zero (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) (n : ℕ) : S.cont_diff_at_complex_linear_apply^[n] x ≠ 0 := by
  intro h0
  have hX : (X (Sum.inl ⟨0, S.pos⟩) : S.R) ∉ S.I := fun h =>
    X_ne_zero (R := base_field) (⟨0, S.pos⟩ : Fin S.n) (S.indep _ (by simpa using h))
  obtain ⟨j, hj⟩ := hx.2 n 1 1 _ one_pos (isHomogeneous_X _ _) hX
  apply hj
  rw [one_mul, add_comm, Function.iterate_add_apply, h0,
    Function.iterate_fixed S.theta_map_zero j, eval_X, Pi.zero_apply]
theorem DerivationEmbeddingInvariance.eval_smul_of_is_homogeneous_1 {R ι : Type} [CommRing R] [Fintype ι] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : R) (y : ι → R) : eval (c • y) P = c ^ m * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, s i = m := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem DerivationEmbeddingInvariance.theta_map_smul (S : DerivationEmbeddingInvariance base_field) (c : base_field) (y : S.ι → base_field) :
    S.cont_diff_at_complex_linear_apply (c • y) = c ^ S.d • S.cont_diff_at_complex_linear_apply y := by
  funext i
  simp only [BigradedVariableIdeal.cont_diff_at_complex_linear_apply, Pi.smul_apply, smul_eq_mul]
  exact DerivationEmbeddingInvariance.eval_smul_of_is_homogeneous_1 (S.induced_element_map i) c y

theorem DerivationEmbeddingInvariance.iterate_theta_map_smul (S : DerivationEmbeddingInvariance base_field) (c : base_field) (y : S.ι → base_field) (k : ℕ) :
    S.cont_diff_at_complex_linear_apply^[k] (c • y) = c ^ S.d ^ k • S.cont_diff_at_complex_linear_apply^[k] y := by
  induction k generalizing c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, DerivationEmbeddingInvariance.theta_map_smul, ih, pow_succ',
      pow_mul]

theorem DerivationEmbeddingInvariance.iterate_multiple_eq_smul (S : DerivationEmbeddingInvariance base_field) {z : S.ι → base_field} {p : ℕ} {t : base_field}
    (h : S.cont_diff_at_complex_linear_apply^[p] z = t • z) (j : ℕ) : ∃ s : base_field, S.cont_diff_at_complex_linear_apply^[p * j] z = s • z := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s ^ S.d ^ p * t, ?_⟩
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hs, DerivationEmbeddingInvariance.iterate_theta_map_smul, h, smul_smul]

theorem DerivationEmbeddingInvariance.exists_nonzero_linear_form_vanishing {n : ℕ} (hn : 1 < n) (w : Fin n → base_field) :
    ∃ Q : MvPolynomial (Fin n) base_field, Q ≠ 0 ∧ Q.IsHomogeneous 1 ∧ eval w Q = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have eva_108 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hw : w i₀ = 0
  · exact ⟨X i₀, X_ne_zero i₀, isHomogeneous_X base_field i₀, by simpa using hw⟩
  · refine ⟨C (w i₁) * X i₀ - C (w i₀) * X i₁, ?_, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _),
      by simp; ring⟩
    intro hQ
    have := congrArg (eval (Pi.single i₁ 1)) hQ
    simp [eva_108] at this
    exact hw this

theorem DerivationEmbeddingInvariance.iterate_ne_smul_iterate (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) (hn : 1 < S.n) {m n : ℕ} (h : m ≠ n) (c : base_field) :
    S.cont_diff_at_complex_linear_apply^[m] x ≠ c • S.cont_diff_at_complex_linear_apply^[n] x := by
  intro hmn
  obtain ⟨a, p, t, hp, hat⟩ : ∃ a p : ℕ, ∃ t : base_field, 0 < p ∧ S.cont_diff_at_complex_linear_apply^[p] (S.cont_diff_at_complex_linear_apply^[a] x) = t • S.cont_diff_at_complex_linear_apply^[a] x := by
    rcases lt_or_gt_of_ne h with hlt | hlt
    · have hc : c ≠ 0 := by
        rintro rfl
        exact S.dense_aeval_ne_zero hx m (by simpa using hmn)
      refine ⟨m, n - m, c⁻¹, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · refine ⟨n, m - n, c, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]
  obtain ⟨Q, h_ne_zero_368, h_loc_3705, hQz⟩ := DerivationEmbeddingInvariance.exists_nonzero_linear_form_vanishing hn fun i => S.cont_diff_at_complex_linear_apply^[a] x (.inl i)
  have hP1 : (rename Sum.inl Q : S.R).IsHomogeneous 1 := h_loc_3705.rename_isHomogeneous
  have h_mem_2304 : (rename Sum.inl Q : S.R) ∉ S.I := fun hP => h_ne_zero_368 (S.indep Q hP)
  obtain ⟨j, hj⟩ := hx.2 a p 1 _ hp hP1 h_mem_2304
  obtain ⟨s, hs⟩ := S.iterate_multiple_eq_smul hat j
  apply hj
  rw [add_comm, Function.iterate_add_apply, hs, DerivationEmbeddingInvariance.eval_smul_of_is_homogeneous_1 hP1, eval_rename]
  simp [Function.comp_def, hQz]
theorem DerivationEmbeddingInvariance.orbit_satisfies_evaluation_condition (S : DerivationEmbeddingInvariance base_field) {x : S.ι → base_field} (hx : S.power_series_evaluation_condition x) (n : ℕ) :
    S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[n] x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro P hP
    change aeval (fun i => aeval (S.cont_diff_at_complex_linear_apply^[n] x) (S.F i)) P = 0
    rw [← aeval_bind₁]
    exact ih (S.maps P hP)

open Height in
theorem DerivationEmbeddingInvariance.exists_proportional_of_bounded_height {ι : Type} [Fintype ι] (K : translated_modular_norm) (y : ℕ → ι → base_field)
    (hK : ∀ n i, y n i ∈ K.F) (h0 : ∀ n, y n ≠ 0) (B : ℝ) (hB : ∀ n, affineHeight_1 (y n) ≤ B) :
    ∃ m n, m ≠ n ∧ ∃ c : base_field, y m = c • y n := by
  set y' : ℕ → ι → K.F := fun n i => ⟨y n i, hK n i⟩ with hy'
  have hpos : (0 : ℝ) < Module.finrank ℚ K.F := by
    have := K.fin
    exact_mod_cast Module.finrank_pos
  have exh_100 : ∀ n, logHeight (y' n) ≤ B * Module.finrank ℚ K.F := by
    intro n
    have h := affine_height_embedding_1 K (y' n)
    have h' : affineHeight_1 (fun i => ((y' n i : K.F) : base_field)) = affineHeight_1 (y n) := rfl
    have hb := hB n
    rw [← h', h, div_le_iff₀ hpos] at hb
    exact hb
  have hi : ∀ n, ∃ i, y n i ≠ 0 := fun n => Function.ne_iff.1 (h0 n)
  choose i hi using hi
  set z : ℕ → ι → K.F := fun n j => y' n j / y' n (i n) with hz
  have hzt : ∀ n, z n ∈ Set.pi Set.univ fun _ => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F} := by
    intro n j _
    change logHeight₁ (y' n j / y' n (i n)) ≤ _
    rw [logHeight₁_div_eq_logHeight]
    have hc : ![y' n j, y' n (i n)] = y' n ∘ ![j, i n] := by
      funext k
      fin_cases k <;> rfl
    rw [hc]
    exact (logHeight_comp_le _ _).trans (exh_100 n)
  have hfin := Set.Finite.pi (t := fun (_ : ι) => {a : K.F | logHeight₁ a ≤ B * Module.finrank ℚ K.F})
    fun _ => NumberField.finite_setOfPred_logHeight₁_le K.F _
  obtain ⟨m, n, hmn, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hzt hfin
  refine ⟨m, n, hmn.ne, y m (i m) / y n (i n), ?_⟩
  funext j
  have hj := congrArg (fun w : ι → K.F => ((w j : K.F) : base_field)) he
  simp only [hz, hy', IntermediateField.coe_div] at hj
  have hm := hi m
  have hn := hi n
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linear_combination hj

theorem DerivationEmbeddingInvariance.orbit_height_le_geometric (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) (hn : 1 < S.n) : ∃ c C : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, c * S.d ^ n ≤ affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n] x) ∧ affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n] x) ≤ C * S.d ^ n := by
  obtain ⟨C0, analytic_geometry⟩ := S.affine_height_error_le
  have hon := S.orbit_satisfies_evaluation_condition hx.1
  set h : ℕ → ℝ := fun n => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n] x) with hh
  have hrec : ∀ n, |h (n + 1) - S.d * h n| ≤ C0 := by
    intro n
    simp only [hh, Function.iterate_succ_apply']
    exact analytic_geometry _ (hon n)
  have h_le_6914 : 0 ≤ C0 := (abs_nonneg _).trans (hrec 0)
  have hd : (2 : ℝ) ≤ S.d := by exact_mod_cast S.two_le
  set B : ℝ := C0 / (S.d - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg h_le_6914 (by linarith)
  have h_le_2249 : ((S.d : ℝ) - 1) * B = C0 := by
    have exists_normalized_moment_derivative : (S.d : ℝ) - 1 ≠ 0 := by linarith
    rw [hB, mul_div_cancel₀ _ exists_normalized_moment_derivative]
  have up : ∀ n, h n + B ≤ (S.d : ℝ) ^ n * (h 0 + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := (abs_le.1 (hrec n)).2
      have hdn : (0 : ℝ) ≤ S.d := by linarith
      calc h (n + 1) + B ≤ S.d * (h n + B) := by nlinarith
        _ ≤ S.d * ((S.d : ℝ) ^ n * (h 0 + B)) := mul_le_mul_of_nonneg_left ih hdn
        _ = (S.d : ℝ) ^ (n + 1) * (h 0 + B) := by ring
  by_cases hN : ∃ N, B < h N
  · obtain ⟨N, hN⟩ := hN
    have h_le_4383 : (0 : ℝ) < (S.d : ℝ) ^ N := by positivity
    refine ⟨(h N - B) / (S.d : ℝ) ^ N, h 0 + B, div_pos (by linarith) h_le_4383, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n h_le_7275 => ⟨?_, ?_⟩⟩
    · have low : ∀ n, N ≤ n → (S.d : ℝ) ^ (n - N) * (h N - B) ≤ h n - B := by
        intro n h_le_7275
        induction n, h_le_7275 using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          have := (abs_le.1 (hrec n)).1
          have hdn : (0 : ℝ) ≤ S.d := by linarith
          calc (S.d : ℝ) ^ (n + 1 - N) * (h N - B) = S.d * ((S.d : ℝ) ^ (n - N) * (h N - B)) := by
                rw [Nat.sub_add_comm hn, pow_succ]; ring
            _ ≤ S.d * (h n - B) := mul_le_mul_of_nonneg_left ih hdn
            _ ≤ h (n + 1) - B := by nlinarith
      have ten_101 : (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (S.d : ℝ) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel h_le_7275]
      have := low n h_le_7275
      change (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n ≤ h n
      have he : (h N - B) / (S.d : ℝ) ^ N * (S.d : ℝ) ^ n = (S.d : ℝ) ^ (n - N) * (h N - B) := by
        rw [ten_101]; field_simp
      linarith
    · change h n ≤ (h 0 + B) * (S.d : ℝ) ^ n
      have := up n
      nlinarith
  · simp only [not_exists, not_lt] at hN
    exfalso
    obtain ⟨K, hKf, hK, -⟩ := S.exists_field_of_definition_1 x
    obtain ⟨m, n, hmn, c, hc⟩ := DerivationEmbeddingInvariance.exists_proportional_of_bounded_height ⟨K, hKf⟩ (fun n => S.cont_diff_at_complex_linear_apply^[n] x)
      (fun n i => hK n i) (fun n => S.dense_aeval_ne_zero hx n) B hN
    exact S.iterate_ne_smul_iterate hx hn hmn c hc
theorem DerivationEmbeddingInvariance.exists_log_height_bound_homogeneous_iterates {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] {d : ℕ} (hd : 2 ≤ d) (F : ι → MvPolynomial ι K) (hF : ∀ i, (F i).IsHomogeneous d) :
    ∃ B : ℝ, ∀ (z : ι → K) (n : ℕ), Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
  classical
  let G : Option ι → MvPolynomial (Option ι) K :=
    fun o => o.elim (MvPolynomial.X none ^ d) fun i => MvPolynomial.rename some (F i)
  have hG : ∀ o, (G o).IsHomogeneous d := by
    rintro (_ | i)
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · exact (hF i).rename_isHomogeneous
  have exists_square_parameter_configuration : ∀ y : ι → K, (fun o => MvPolynomial.eval (fun o : Option ι => o.elim 1 y) (G o)) =
      fun o : Option ι => o.elim 1 fun i => MvPolynomial.eval y (F i) := by
    intro y
    funext o
    rcases o with _ | i
    · simp [G]
    · simp only [G, Option.elim_some, MvPolynomial.eval_rename]
      rfl
  set B := Real.log (max (Height.mulHeightBound G) 1) with h_arg_4920
  have hB : 0 ≤ B := Real.log_nonneg (le_max_right _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨B, fun z n => ?_⟩
  have key : ∀ n : ℕ, Height.logHeight (fun o : Option ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (F i))^[n] z)) + B ≤
        d ^ n * (Height.logHeight (fun o : Option ι => o.elim 1 z) + B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Height.logHeight_eval_le hG
        (fun o : Option ι => o.elim 1 ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      rw [exists_square_parameter_configuration] at h1
      rw [Function.iterate_succ_apply', pow_succ]
      have h0 := Height.logHeight_nonneg (fun o : Option ι => o.elim 1
        ((fun y i => MvPolynomial.eval y (F i))^[n] z))
      nlinarith
  linarith [key n]

theorem DerivationEmbeddingInvariance.coordinate_height_le_geometric (S : DerivationEmbeddingInvariance base_field) (x : S.ι → base_field) : ∃ C : ℝ, ∀ n j, affineHeight_1 ![1, S.cont_diff_at_complex_linear_apply^[n] x j] ≤ C * S.d ^ n := by
  classical
  let c : S.ι ⊕ (Σ i, (S.F i).support) → base_field := Sum.elim x fun p => (S.F p.1).coeff p.2
  let K := translated_modular_norm.gen c
  have hx : ∀ i, x i ∈ K.F := fun i => translated_modular_norm.coordinate_mem_generated_field c (Sum.inl i)
  have hF : ∀ i, S.F i ∈ Set.range (MvPolynomial.map (algebraMap K.F base_field)) := by
    intro i
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp ha
    exact ⟨⟨_, translated_modular_norm.coordinate_mem_generated_field c (Sum.inr ⟨i, ⟨m, hm⟩⟩)⟩, rfl⟩
  choose AdmissibleMatrixHypotheses h_monic_23 using hF
  have hom : ∀ i, (AdmissibleMatrixHypotheses i).IsHomogeneous S.d := by
    intro i m hm
    apply S.induced_element_map i
    rw [← h_monic_23 i, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (algebraMap K.F base_field).injective).mpr hm
  obtain ⟨B, hB⟩ := DerivationEmbeddingInvariance.exists_log_height_bound_homogeneous_iterates S.two_le AdmissibleMatrixHypotheses hom
  let z : S.ι → K.F := fun i => ⟨x i, hx i⟩
  have happ : ∀ y : S.ι → K.F, S.cont_diff_at_complex_linear_apply (fun i => (y i : base_field)) =
      fun i => ((MvPolynomial.eval y (AdmissibleMatrixHypotheses i) : K.F) : base_field) := by
    intro y
    funext i
    show MvPolynomial.aeval _ (S.F i) = _
    rw [← h_monic_23 i, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
    exact (MvPolynomial.eval₂_comp_left (algebraMap K.F base_field) (RingHom.id _) y (AdmissibleMatrixHypotheses i)).symm
  have h_loc_11490 : ∀ n, S.cont_diff_at_complex_linear_apply^[n] x =
      fun i => (((fun y i => MvPolynomial.eval y (AdmissibleMatrixHypotheses i))^[n] z i : K.F) : base_field) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, happ]
  refine ⟨(Height.logHeight (fun o : Option S.ι => o.elim 1 z) + B) / Module.finrank ℚ K.F,
    fun n j => ?_⟩
  have hw : ![(1 : base_field), S.cont_diff_at_complex_linear_apply^[n] x j] = fun k => ((((fun o : Option S.ι => o.elim 1
      ((fun y i => MvPolynomial.eval y (AdmissibleMatrixHypotheses i))^[n] z)) ∘ ![none, some j]) k : K.F) : base_field) := by
    rw [h_loc_11490]
    funext k
    fin_cases k <;> rfl
  rw [hw, affine_height_embedding_1]
  have hr : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  calc _ ≤ _ := Height.logHeight_comp_le _ _
    _ ≤ _ := hB z n
    _ = _ := mul_comm _ _
theorem DerivationEmbeddingInvariance.interpolant_ne_defining_ideal (S : DerivationEmbeddingInvariance base_field) {D : Ideal S.R} (hD : S.is_metric_interpolant D) : D ≠ S.I := by
  rintro rfl
  obtain ⟨-, -, trace_bound_of_entry_bounds⟩ := hD
  let y : Fin S.n → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X (Sum.inl i))
  have hy : AlgebraicIndependent base_field y := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (aeval y : MvPolynomial (Fin S.n) base_field →ₐ[base_field] S.R ⧸ S.I) =
        (Ideal.Quotient.mkₐ base_field S.I).comp (rename Sum.inl) := by
      ext i; simp [y]
    rw [hcomp, injective_iff_map_eq_zero]
    intro P hP
    exact S.indep P (Ideal.Quotient.eq_zero_iff_mem.mp hP)
  have hle := hy.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hle
  have hfin : Algebra.trdeg base_field (S.R ⧸ S.I) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans trace_bound_of_entry_bounds.le) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at trace_bound_of_entry_bounds hle
  norm_cast at trace_bound_of_entry_bounds hle
  omega

theorem DerivationEmbeddingInvariance.exists_homogeneous_mem_interpolant_not_mem_ideal (S : DerivationEmbeddingInvariance base_field) {D : Ideal S.R} (hD : S.is_metric_interpolant D) (h : S.embedded_point_condition D) :
    ∃ (m : ℕ) (g : S.R), g.IsHomogeneous m ∧ g ∉ S.I ∧ g ∈ D := by
  have hT : S.SublatticeShiftAndTailConditions := fun p hp hp0 => absurd (Nat.cast_eq_zero.mp hp0) hp.ne_zero
  have hH : Hom D := S.homogeneous_of_embedded_interpolant hT hD h
  obtain ⟨P, h_loc_22298, h_mem_2304⟩ : ∃ P ∈ D, P ∉ S.I := by
    by_contra hc
    push Not at hc
    exact S.interpolant_ne_defining_ideal hD (le_antisymm (fun P hP => hc P hP) hD.2.1)
  by_contra hc
  push Not at hc
  apply h_mem_2304
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  by_contra hm
  exact hc m _ (homogeneousComponent_isHomogeneous m P) hm (hH P h_loc_22298 m)

theorem DerivationEmbeddingInvariance.iterate_push_le_vanishing_ideal (S : DerivationEmbeddingInvariance base_field) {x : S.ι → base_field} {D : Ideal S.R} (h : D ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x) (j : ℕ) :
    S.push^[j] D ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (S.cont_diff_at_complex_linear_apply^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.annihilation_of_stable_ideal]
    exact Ideal.comap_mono ih

theorem DerivationEmbeddingInvariance.exists_mem_interpolant_eval_ne_zero (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) {D} (hD : S.is_metric_interpolant D) (h : S.embedded_point_condition D) : ∃ P ∈ D, eval x P ≠ 0 := by
  have key : ∀ (y : S.ι → base_field) (P : S.R), (aeval y : S.R →ₐ[base_field] base_field) P = eval y P := fun _ _ => rfl
  by_contra hc
  push Not at hc
  have hle : D ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x := fun P hP => by
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, key]
    exact hc P hP
  obtain ⟨π, hπ, hper⟩ := (S.embedded_point_iff_unique_periodic_preimage hD).1 h
  have hfix : S.push^[π] D = D := (hper D hD).2 rfl
  obtain ⟨m, g, hg, h_loc_6318, h_mem_12⟩ := S.exists_homogeneous_mem_interpolant_not_mem_ideal hD h
  obtain ⟨j, hj⟩ := hx.2 0 π m g hπ hg h_loc_6318
  rw [zero_add] at hj
  have hD' : D ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (S.cont_diff_at_complex_linear_apply^[π * j] x) := by
    have exists_strip_exp_power := S.iterate_push_le_vanishing_ideal hle (π * j)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at exists_strip_exp_power
  have house_zero_2 := hD' h_mem_12
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, key] at house_zero_2
  exact hj house_zero_2

namespace RationalUltrascale
variable (σ : RationalUltrascale) {ι : Type} [Fintype ι]
def mem_of_iterate_smul_relation (S : DerivationEmbeddingInvariance base_field) (x : S.ι → base_field) (n : σ.I → ℕ) : S.ι → σ.Q := fun j => ((fun i => S.cont_diff_at_complex_linear_apply^[n i] x j : σ.I → base_field) : σ.Q)
def separates_subsets (d : ℕ) (n : σ.I → ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ i in σ.U, c * d ^ n i ≤ σ.J i ∧ σ.J i ≤ C * d ^ n i
theorem evaluation_condition_theta_map {Ω : Type} [Field Ω] [Algebra base_field Ω] (S : DerivationEmbeddingInvariance base_field) {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y) :
    S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply y) := by
  intro P hP
  have h := hy (S.maps P hP)
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, MvPolynomial.aeval_bind₁] at h
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  exact h

theorem evaluation_condition_iterate_1 {Ω : Type} [Field Ω] [Algebra base_field Ω] (S : DerivationEmbeddingInvariance base_field) {y : S.ι → Ω} (hy : S.power_series_evaluation_condition y)
    (m : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[m] y) := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact evaluation_condition_theta_map S ih

theorem iterate_satisfies_evaluation (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.power_series_evaluation_condition x) (n : σ.I → ℕ) : S.power_series_evaluation_condition (σ.mem_of_iterate_smul_relation S x n) := by
  intro P hP
  rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  let φ : (σ.I → base_field) →ₐ[base_field] σ.Q := { Germ.coeRingHom (σ.U : Filter σ.I) with commutes' := fun _ => rfl }
  have hφ : σ.mem_of_iterate_smul_relation S x n = fun j => φ (fun i => S.cont_diff_at_complex_linear_apply^[n i] x j) := rfl
  have hP0 : aeval (fun j i => S.cont_diff_at_complex_linear_apply^[n i] x j) P = 0 := by
    funext i
    have h := evaluation_condition_iterate_1 S hx (n i) hP
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at h
    have e := MvPolynomial.comp_aeval_apply (fun j i => S.cont_diff_at_complex_linear_apply^[n i] x j) (Pi.evalAlgHom base_field (fun _ => base_field) i) P
    simpa using e.trans h
  rw [hφ, ← MvPolynomial.comp_aeval_apply, hP0, map_zero]
theorem map_iterate_eq_succ (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) : S.cont_diff_at_complex_linear_apply (σ.mem_of_iterate_smul_relation S x n) = σ.mem_of_iterate_smul_relation S x fun i => n i + 1 := by
  funext j
  have key : ∀ (f : S.ι → σ.I → base_field) (P : MvPolynomial S.ι base_field),
      aeval (fun k => ((f k : σ.I → base_field) : σ.Q)) P = ((fun i => aeval (fun k => f k i) P : σ.I → base_field) : σ.Q) := by
    intro f P
    have h1 : (fun i => aeval (fun k => f k i) P) = eval₂ (Pi.constRingHom σ.I base_field) f P := by
      funext i
      exact (MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : σ.I => base_field) i)
        (Pi.constRingHom σ.I base_field) f P).symm
    rw [h1]
    exact (MvPolynomial.eval₂_comp_left (Germ.coeRingHom (σ.U : Filter σ.I)) (Pi.constRingHom σ.I base_field) f P).symm
  show aeval (fun k => ((fun i => S.cont_diff_at_complex_linear_apply^[n i] x k : σ.I → base_field) : σ.Q)) (S.F j) = _
  rw [key]
  congr 1
  funext i
  rw [Function.iterate_succ_apply']
  rfl
theorem separates_subsets.fg_adjoin_and_is_transcendence_basis {σ : RationalUltrascale} {d : ℕ} {n : σ.I → ℕ} (h : σ.separates_subsets d n) (hd : 0 < d) (u : ℕ) :
    (∀ᶠ i in σ.U, u ≤ n i) ∧ σ.separates_subsets d fun i => n i - u := by
  obtain ⟨c, C, hc, exi_115⟩ := h
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdu : (0 : ℝ) < (d : ℝ) ^ u := pow_pos (by exact_mod_cast hd) u
  have blo_104 : ∀ᶠ i in σ.U, |C| * (d : ℝ) ^ u < σ.J i := σ.tendsto_div_zero_of_mul_lt_denominator.eventually (eventually_gt_atTop _)
  have hu : ∀ᶠ i in σ.U, u ≤ n i := by
    filter_upwards [exi_115, blo_104] with i hi hJi
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (d : ℝ) ^ n i ≤ (d : ℝ) ^ u := pow_le_pow_right₀ exists_normalized_moment_derivative hlt.le
    have h2 : C * (d : ℝ) ^ n i ≤ |C| * (d : ℝ) ^ u :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))
    linarith [hi.2]
  refine ⟨hu, c * (d : ℝ) ^ u, C * (d : ℝ) ^ u, mul_pos hc hdu, ?_⟩
  filter_upwards [exi_115, hu] with i hi hui
  have e : (d : ℝ) ^ n i = (d : ℝ) ^ u * (d : ℝ) ^ (n i - u) := by
    rw [← pow_add, Nat.add_sub_cancel' hui]
  rw [e] at hi
  exact ⟨by rw [mul_assoc]; exact hi.1, by rw [mul_assoc]; exact hi.2⟩
theorem projective_condition_iterate (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) (h : σ.separates_subsets S.d n) (j) : σ.projective_point_field_condition (σ.mem_of_iterate_smul_relation S x n j) := by
  obtain ⟨K, hK, hmem, -⟩ := S.exists_field_of_definition_1 x
  have hrep : ∀ᶠ i in σ.U, σ.rep (σ.mem_of_iterate_smul_relation S x n j) i = S.cont_diff_at_complex_linear_apply^[n i] x j :=
    σ.eventually_rep_mk_eq fun i => S.cont_diff_at_complex_linear_apply^[n i] x j
  refine ⟨⟨Module.finrank ℚ K, hrep.mono fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hi]
    have exists_weighted_homogeneous_monic_relation := minpoly.natDegree_le (A := ℚ) (⟨_, hmem (n i) j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at exists_weighted_homogeneous_monic_relation
  · obtain ⟨C, hC⟩ := bounded_height_on_finite_extension K
    refine le_antisymm ?_ bot_le
    rw [exists_integral_tuple_nonvanishing, padic_limit_eq_of_congruent]
    calc σ.valuation_aggregate_1 (fun i => ENNReal.ofReal (base_field_height (σ.rep (σ.mem_of_iterate_smul_relation S x n j) i)))
        ≤ σ.valuation_aggregate_1 (fun _ => ENNReal.ofReal C) := σ.valuation_functional_mono (hrep.mono fun i hi => by
          rw [hi]; exact ENNReal.ofReal_le_ofReal (hC _ (hmem _ _)))
      _ = 0 := σ.normalized_limit_const ENNReal.ofReal_ne_top
  · obtain ⟨c, _, hc, blo_104⟩ := h
    obtain ⟨C, hC⟩ := S.coordinate_height_le_geometric x
    have bounded_field_representation_one : ∀ᶠ i in σ.U, σ.rep 1 i = 1 :=
      (σ.representative_ring_identities 1 1 1 0).mono fun i hi => by simpa using hi.2.2.2.2.1
    have hf : ∀ᶠ i in σ.U, (fun l => σ.rep (![1, σ.mem_of_iterate_smul_relation S x n j] l) i) = ![1, S.cont_diff_at_complex_linear_apply^[n i] x j] :=
      (bounded_field_representation_one.and hrep).mono fun i hi => by
        funext l; fin_cases l <;> simp [hi.1, hi.2]
    have hle : ∀ᶠ i in σ.U,
        c * affineHeight_1 (fun l => σ.rep (![1, σ.mem_of_iterate_smul_relation S x n j] l) i) ≤ max C 0 * σ.J i + 0 :=
      (hf.and blo_104).mono fun i hi' => by
        obtain ⟨hi, hJi, -⟩ := hi'
        rw [hi, add_zero]
        have hd : (0 : ℝ) ≤ (S.d : ℝ) ^ n i := by positivity
        calc c * affineHeight_1 ![1, S.cont_diff_at_complex_linear_apply^[n i] x j] ≤ c * (max C 0 * S.d ^ n i) := by
              gcongr; exact (hC _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
          _ = max C 0 * (c * S.d ^ n i) := by ring
          _ ≤ max C 0 * σ.J i := by gcongr
    have hlim := σ.filter_weight_le_of_eventually_le hc.le (le_max_right C 0) hle
    rw [σ.projective_generator_bound_eq_one, mul_one] at hlim
    intro htop
    change σ.uniform_bound_of_projective_generators _ = ⊤ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlim
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)
theorem iterate_height_bound (S : DerivationEmbeddingInvariance base_field) (x : S.ι → base_field) (n : σ.I → ℕ) :
    σ.recursive_weight_bound (σ.mem_of_iterate_smul_relation S x n) = σ.uniform_bound_of_projective_generators fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x) := by
  have h : ∀ᶠ i in σ.U, ∀ j, σ.rep (σ.mem_of_iterate_smul_relation S x n j) i = S.cont_diff_at_complex_linear_apply^[n i] x j :=
    Filter.eventually_all.2 fun j => σ.eventually_rep_mk_eq (fun i => S.cont_diff_at_complex_linear_apply^[n i] x j)
  unfold recursive_weight_bound uniform_bound_of_projective_generators
  refine Filter.limsup_congr (h.mono fun i hi => ?_)
  dsimp only
  rw [show (fun j => σ.rep (σ.mem_of_iterate_smul_relation S x n j) i) = S.cont_diff_at_complex_linear_apply^[n i] x from funext hi]
theorem iterate_height_discrepancy_bounded (S : DerivationEmbeddingInvariance base_field) (u : ℕ) : ∃ B : ℝ, ∀ y : S.ι → base_field, S.power_series_evaluation_condition y →
    |affineHeight_1 (S.cont_diff_at_complex_linear_apply^[u] y) - (S.d : ℝ) ^ u * affineHeight_1 y| ≤ B := by
  obtain ⟨C, hC⟩ := S.affine_height_error_le
  induction u with
  | zero => exact ⟨0, fun y _ => by simp⟩
  | succ u ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨C + S.d * B, fun y hy => ?_⟩
    have hon : ∀ m : ℕ, S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[m] y) := by
      intro m
      induction m with
      | zero => exact hy
      | succ m hm => rw [Function.iterate_succ_apply']; exact BigradedVariableIdeal.power_series_evaluation_condition.cont_diff_at_complex_linear_apply hm
    have h1 := hC _ (hon u)
    have h2 := hB y hy
    have hd : (0 : ℝ) ≤ S.d := Nat.cast_nonneg _
    rw [Function.iterate_succ_apply']
    calc |affineHeight_1 (S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[u] y)) - (S.d : ℝ) ^ (u + 1) * affineHeight_1 y|
        = |(affineHeight_1 (S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[u] y)) - S.d * affineHeight_1 (S.cont_diff_at_complex_linear_apply^[u] y)) +
            S.d * (affineHeight_1 (S.cont_diff_at_complex_linear_apply^[u] y) - (S.d : ℝ) ^ u * affineHeight_1 y)| := by ring_nf
      _ ≤ |affineHeight_1 (S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[u] y)) - S.d * affineHeight_1 (S.cont_diff_at_complex_linear_apply^[u] y)| +
            |(S.d : ℝ) * (affineHeight_1 (S.cont_diff_at_complex_linear_apply^[u] y) - (S.d : ℝ) ^ u * affineHeight_1 y)| := abs_add_le _ _
      _ ≤ C + S.d * B := by
        rw [abs_mul, abs_of_nonneg hd]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hd)
theorem subsequence_height_le_scaled_index (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) (hn : 1 < S.n) (n : σ.I → ℕ)
    (h : σ.separates_subsets S.d n) : ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
      ∀ᶠ i in σ.U, a * σ.J i ≤ affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x) ∧ affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x) ≤ b * σ.J i := by
  obtain ⟨c, C, hc, h_loc_19548⟩ := h
  obtain ⟨c', C', hc', h_loc_13473⟩ := S.orbit_height_le_geometric hx hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h_loc_13473
  have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
  have hnN : ∀ᶠ i in σ.U, N ≤ n i := (separates_subsets.fg_adjoin_and_is_transcendence_basis ⟨c, C, hc, h_loc_19548⟩ hd N).1
  refine ⟨c' / max C 1, max (C' / c) 0, div_pos hc' (lt_of_lt_of_le one_pos (le_max_right _ _)),
    le_max_right _ _, (h_loc_19548.and hnN).mono fun i ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  obtain ⟨h4, h5⟩ := hN (n i) h3
  have hp : (0 : ℝ) < (S.d : ℝ) ^ n i := pow_pos (Nat.cast_pos.2 hd) _
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc c' * σ.J i ≤ c' * (max C 1 * (S.d : ℝ) ^ n i) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)) hc'.le
      _ = c' * (S.d : ℝ) ^ n i * max C 1 := by ring
      _ ≤ affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x) * max C 1 := mul_le_mul_of_nonneg_right h4 hM.le
  · calc affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x) ≤ C' * (S.d : ℝ) ^ n i := h5
      _ = C' / c * (c * (S.d : ℝ) ^ n i) := by field_simp
      _ ≤ max (C' / c) 0 * σ.J i := by
        apply mul_le_mul (le_max_left _ _) h1 (mul_pos hc hp).le (le_max_right _ _)
theorem recursive_weight_iterate_bound (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) (hn : 1 < S.n) (n : σ.I → ℕ) (h : σ.separates_subsets S.d n) :
    σ.recursive_weight_bound (σ.mem_of_iterate_smul_relation S x n) ≠ 0 ∧ σ.recursive_weight_bound (σ.mem_of_iterate_smul_relation S x n) ≠ ⊤ ∧
      ∀ u : ℕ, (S.d : ℝ≥0∞) ^ u * σ.recursive_weight_bound (σ.mem_of_iterate_smul_relation S x fun i => n i - u) = σ.recursive_weight_bound (σ.mem_of_iterate_smul_relation S x n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := σ.subsequence_height_le_scaled_index S hx hn n h
  rw [σ.iterate_height_bound]
  refine ⟨?_, ?_, fun u => ?_⟩
  · intro h0
    have := σ.filter_weight_le_of_eventually_le (f := σ.J) (g := fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x)) (C := 0) ha.le zero_le_one
      (hab.mono fun i hi => by simpa using hi.1)
    rw [h0, σ.projective_generator_bound_eq_one, mul_zero, mul_one] at this
    exact (ENNReal.ofReal_pos.2 ha).ne' (nonpos_iff_eq_zero.1 this)
  · have := σ.filter_weight_le_of_eventually_le (f := fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x)) (g := σ.J) (C := 0) zero_le_one hb
      (hab.mono fun i hi => by simpa using hi.2)
    rw [σ.projective_generator_bound_eq_one, mul_one, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · rw [σ.iterate_height_bound]
    obtain ⟨B, hB⟩ := iterate_height_discrepancy_bounded S u
    have hd : 0 < S.d := lt_of_lt_of_le two_pos S.two_le
    have hon : ∀ m : ℕ, S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[m] x) := by
      intro m
      induction m with
      | zero => exact hx.1
      | succ m hm => rw [Function.iterate_succ_apply']; exact BigradedVariableIdeal.power_series_evaluation_condition.cont_diff_at_complex_linear_apply hm
    have exi_115 : ∀ᶠ i in σ.U, |affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x) - (S.d : ℝ) ^ u * affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i - u] x)| ≤ B :=
      (separates_subsets.fg_adjoin_and_is_transcendence_basis h hd u).1.mono fun i hi => by
        have := hB _ (hon (n i - u))
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hi] at this
    have hdu : (0 : ℝ) ≤ (S.d : ℝ) ^ u := pow_nonneg (Nat.cast_nonneg _) _
    have e : ENNReal.ofReal ((S.d : ℝ) ^ u) = (S.d : ℝ≥0∞) ^ u := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h1 := σ.filter_weight_le_of_eventually_le (f := fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x)) (g := fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i - u] x))
      (C := B) zero_le_one hdu (exi_115.mono fun i hi => by linarith [(abs_le.1 hi).2])
    have h2 := σ.filter_weight_le_of_eventually_le (f := fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i - u] x)) (g := fun i => affineHeight_1 (S.cont_diff_at_complex_linear_apply^[n i] x))
      (C := B) hdu zero_le_one (exi_115.mono fun i hi => by linarith [(abs_le.1 hi).1])
    rw [ENNReal.ofReal_one, one_mul, e] at h1 h2
    exact le_antisymm h2 h1
theorem finrank_generated_field_le_prod_degrees (y : ι → base_field) :
    Module.finrank ℚ (translated_modular_norm.gen y).F ≤ ∏ j, (minpoly ℚ (y j)).natDegree := by
  classical
  have key : ∀ s : Finset ι, Module.finrank ℚ (IntermediateField.adjoin ℚ (y '' s)) ≤
      ∏ j ∈ s, (minpoly ℚ (y j)).natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
      exact le_of_eq Finset.prod_empty.symm
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq,
        IntermediateField.adjoin_union]
      refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (y a)).isIntegral
  have hu := key Finset.univ
  rw [Finset.coe_univ, Set.image_univ] at hu
  exact hu

theorem projective_bound_sum_eq_zero (f : ι → σ.I → ℝ) (hf : ∀ j, σ.uniform_bound_of_projective_generators (f j) = 0) :
    (σ.uniform_bound_of_projective_generators fun i => ∑ j, f j i) = 0 := by
  classical
  have key : ∀ s : Finset ι, (σ.uniform_bound_of_projective_generators fun i => ∑ j ∈ s, f j i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [σ.padic_limit_eq_of_congruent] using σ.normalized_limit_const (c := 0) ENNReal.zero_ne_top
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact le_antisymm ((σ.projective_bound_add_le _ _).trans (by rw [hf a, ih, zero_add])) (by simp)
  exact key Finset.univ

theorem weight_le_of_coordinate_inclusion {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0)
    (h : ∀ j, ∃ k, a j = b k) : σ.recursive_weight_bound a ≤ σ.recursive_weight_bound b := by
  have key := σ.weight_le_of_valuation_le a b ha 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    unfold sup_coordinate_valuation
    refine Finset.sup_le fun j _ => ?_
    obtain ⟨k, hk⟩ := h j
    rw [hk]
    exact Finset.le_sup (f := fun k => O.valuation (b k)) (Finset.mem_univ k)
  simpa using key

theorem recursive_weight_ne_top_of_pair (x : ι → σ.Q) (h : ∀ j, σ.recursive_weight_bound ![1, x j] ≠ ⊤) :
    σ.recursive_weight_bound (fun o : Option ι => o.elim 1 x) ≠ ⊤ := by
  classical
  have key : ∀ s : Finset ι,
      σ.recursive_weight_bound (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun o : Option ι => o.elim 1 fun j => if j ∈ (∅ : Finset ι) then x j else 1) = fun _ => 1 := by
        funext o
        cases o <;> simp
      rw [h1, σ.recursive_weight_const_eq_zero]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have hz : (fun o : Option ι => o.elim 1 fun j => if j ∈ s then x j else 1) ≠ 0 := fun h0 => by
        simpa using congrFun h0 none
      have wed_100 : (![1, x a] : Fin 2 → σ.Q) ≠ 0 := fun h0 => by
        simpa using congrFun h0 0
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h a⟩) ?_
      rw [← σ.product_weight_eq_add hz wed_100]
      refine σ.weight_le_of_coordinate_inclusion (fun h0 => by simpa using congrFun h0 none) ?_
      rintro (_ | j)
      · exact ⟨(none, 0), by simp⟩
      · by_cases hj : j = a
        · subst hj
          exact ⟨(none, 1), by simp⟩
        · by_cases hs : j ∈ s
          · exact ⟨(some j, 0), by simp [hj, hs]⟩
          · exact ⟨(none, 0), by simp [hj, hs]⟩
  simpa using key Finset.univ

theorem eventually_bounded_projective_degree (x : ι → σ.Q) (h : ∀ j, σ.projective_point_field_condition (x j)) : (∃ d, ∀ᶠ i in σ.U,
    Module.finrank ℚ (translated_modular_norm.gen fun j => σ.rep (x j) i).F = d) ∧ (σ.uniform_bound_of_projective_generators fun i => ∑ j, base_field_height (σ.rep (x j) i)) = 0 ∧
    (σ.uniform_bound_of_projective_generators fun i => Real.log |(NumberField.discr (translated_modular_norm.gen fun j => σ.rep (x j) i).F : ℝ)|) = 0 ∧ σ.recursive_weight_bound x ≠ ⊤ := by
  have h_loc_2301 : (σ.uniform_bound_of_projective_generators fun i => ∑ j, base_field_height (σ.rep (x j) i)) = 0 :=
    σ.projective_bound_sum_eq_zero (fun j i => base_field_height (σ.rep (x j) i)) fun j => (h j).2.1
  obtain ⟨d, hd⟩ : ∃ d, ∀ᶠ i in σ.U, Module.finrank ℚ (translated_modular_norm.gen fun j => σ.rep (x j) i).F = d := by
    choose D hD using fun j => (h j).1
    have hB : ∀ᶠ i in σ.U, ∃ a : Fin (∏ j, D j + 1),
        Module.finrank ℚ (translated_modular_norm.gen fun j => σ.rep (x j) i).F = a := by
      filter_upwards [Filter.eventually_all.2 hD] with i hi
      refine ⟨⟨_, Nat.lt_succ_of_le ((finrank_generated_field_le_prod_degrees _).trans ?_)⟩, rfl⟩
      exact Finset.prod_le_prod fun j _ => hi j
    obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hB
    exact ⟨a, ha⟩
  refine ⟨⟨d, hd⟩, h_loc_2301, ?_, ?_⟩
  · have key := σ.filter_weight_le_of_eventually_le (f := fun i => Real.log |(NumberField.discr (translated_modular_norm.gen fun j => σ.rep (x j) i).F : ℝ)|)
      (g := fun i => ∑ j, base_field_height (σ.rep (x j) i)) (p := 1) (q := (d : ℝ) ^ 3) (C := 0) zero_le_one
      (by positivity) (by
        filter_upwards [hd] with i hi
        have hle := nat_abs_discr_le_of_generator fun j => σ.rep (x j) i
        rw [hi] at hle
        linarith)
    rw [h_loc_2301, mul_zero, ENNReal.ofReal_one, one_mul] at key
    exact le_antisymm key (by simp)
  · by_cases hx : x = 0
    · rw [hx, show (0 : ι → σ.Q) = fun _ => 0 from rfl, σ.recursive_weight_const_eq_zero]
      exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top (σ.recursive_weight_ne_top_of_pair x fun j => (h j).2.2)
        (σ.weight_le_of_coordinate_inclusion hx fun j => ⟨some j, rfl⟩)
theorem minpoly_degree_le_prod_of_mem_sup {x y z : base_field} (hz : z ∈ ℚ⟮x⟯ ⊔ ℚ⟮y⟯) :
    (minpoly ℚ z).natDegree ≤ (minpoly ℚ x).natDegree * (minpoly ℚ y).natDegree := by
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have := adjoin.finiteDimensional hx
  have := adjoin.finiteDimensional hy
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz⟩ : ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) := minpoly.natDegree_le _
    _ ≤ Module.finrank ℚ ℚ⟮x⟯ * Module.finrank ℚ ℚ⟮y⟯ := finrank_sup_le _ _
    _ = _ := by rw [adjoin.finrank hx, adjoin.finrank hy]

theorem max_one_mul_max_one_le {M : Type} [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M]
    {x y s : M} (h1 : 1 ≤ s) (hx : x ≤ s) (hy : y ≤ s) (hxy : x * y ≤ s) : max 1 x * max 1 y ≤ s := by
  rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h'
  · rwa [max_eq_right h, max_eq_right h']
  · rwa [max_eq_right h, max_eq_left h', mul_one]
  · rwa [max_eq_left h, max_eq_right h', one_mul]
  · rwa [max_eq_left h, max_eq_left h', one_mul]

theorem pair_weight_triangle_bound {a b c g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over base_field O →
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) :
    σ.recursive_weight_bound ![1, c] ≤ σ.recursive_weight_bound ![1, a] + σ.recursive_weight_bound ![1, b] := by
  have eva_108 : ∀ t : σ.Q, (![1, t] : Fin 2 → σ.Q) ≠ 0 := fun t ht => by
    simpa using congr_fun ht 0
  rw [← σ.product_weight_eq_add (eva_108 a) (eva_108 b)]
  have key := σ.weight_le_of_valuation_le ![1, c] (fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2) (eva_108 c) 1 1 hg
    (fun O hO => by
      have wed_100 : ∀ t : σ.Q, sup_coordinate_valuation O ![1, t] = max 1 (O.valuation t) := fun t => by
        simp [sup_coordinate_valuation, Fin.univ_succ]
      have hle : ∀ p : Fin 2 × Fin 2, O.valuation (![1, a] p.1 * ![1, b] p.2) ≤
          sup_coordinate_valuation O fun p : Fin 2 × Fin 2 => ![1, a] p.1 * ![1, b] p.2 := fun p =>
        Finset.le_sup (f := fun p : Fin 2 × Fin 2 => O.valuation (![1, a] p.1 * ![1, b] p.2))
          (Finset.mem_univ p)
      rw [pow_one, pow_one, wed_100]
      refine (h O hO).trans (max_one_mul_max_one_le ?_ ?_ ?_ ?_)
      · simpa using hle (0, 0)
      · simpa using hle (1, 0)
      · simpa using hle (0, 1)
      · simpa using hle (1, 1))
  simpa using key

theorem projective_condition_of_base_field (c : base_field) : σ.projective_point_field_condition (algebraMap base_field σ.Q c) := by
  have hrep : ∀ᶠ i in σ.U, σ.rep (algebraMap base_field σ.Q c) i = c :=
    (σ.representative_ring_identities 0 0 c 0).mono fun i h => h.2.2.2.2.1
  refine ⟨⟨(minpoly ℚ c).natDegree, hrep.mono fun i hi => by rw [hi]⟩, ?_, ?_⟩
  · have hle := σ.filter_weight_le_of_eventually_le (f := fun i => base_field_height (σ.rep (algebraMap base_field σ.Q c) i)) (g := fun _ => 0)
      (p := 1) (q := 1) (C := base_field_height c) zero_le_one zero_le_one (hrep.mono fun i hi => by simp [hi])
    have h0 : σ.uniform_bound_of_projective_generators (fun _ => (0 : ℝ)) = 0 := by
      rw [padic_limit_eq_of_congruent]; exact σ.normalized_limit_const ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_one, one_mul, h0] at hle
    exact le_antisymm hle zero_le
  · have key := σ.weight_le_of_valuation_le ![1, algebraMap base_field σ.Q c] (fun _ : Fin 1 => (1 : σ.Q))
      (fun h => by simpa using congr_fun h 0) 1 1 one_ne_zero (fun O hO => by
        have hc : O.valuation (algebraMap base_field σ.Q c) ≤ 1 := O.valuation_le_one ⟨_, hO c⟩
        simp [sup_coordinate_valuation, Fin.univ_succ, hc])
    rw [σ.recursive_weight_const_eq_zero] at key
    exact ne_top_of_le_ne_top ENNReal.zero_ne_top (by simpa using key)

theorem projective_point_condition_of_weight_bound {a b c : σ.Q} (ha : σ.projective_point_field_condition a) (hb : σ.projective_point_field_condition b)
    (hc : ∀ᶠ i in σ.U, ∀ E : Subfield base_field, σ.rep a i ∈ E → σ.rep b i ∈ E → σ.rep c i ∈ E)
    (hg : σ.recursive_weight_bound ![1, c] ≤ σ.recursive_weight_bound ![1, a] + σ.recursive_weight_bound ![1, b]) : σ.projective_point_field_condition c := by
  obtain ⟨⟨D, hD⟩, hra, hga⟩ := ha
  obtain ⟨⟨D', hD'⟩, computability_principle_3, hgb⟩ := hb
  refine ⟨⟨D * D', ?_⟩, ?_, ?_⟩
  · filter_upwards [hc, hD, hD'] with i hi h1 h2
    refine (minpoly_degree_le_prod_of_mem_sup ?_).trans (Nat.mul_le_mul h1 h2)
    exact hi (ℚ⟮σ.rep a i⟯ ⊔ ℚ⟮σ.rep b i⟯).toSubfield
      ((le_sup_left : ℚ⟮σ.rep a i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
      ((le_sup_right : ℚ⟮σ.rep b i⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
  · have hle := σ.filter_weight_le_of_eventually_le (f := fun i => base_field_height (σ.rep c i)) (g := fun i => base_field_height (σ.rep a i) + base_field_height (σ.rep b i))
      (p := 1) (q := 1) (C := 0) zero_le_one zero_le_one (hc.mono fun i hi => by
        have := height_le_sum_of_generators ![σ.rep a i, σ.rep b i] (a := σ.rep c i) fun E hE => hi E (hE 0) (hE 1)
        simpa [Fin.sum_univ_two] using this)
    simp only [ENNReal.ofReal_one, one_mul] at hle
    have := hle.trans (σ.projective_bound_add_le _ _)
    unfold exists_integral_tuple_nonvanishing at hra computability_principle_3 ⊢
    rw [hra, computability_principle_3, add_zero] at this
    exact le_antisymm this zero_le
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hga, hgb⟩) hg

theorem exists_small_entry_of_triangle_sum_le : ∃ E : IntermediateField base_field σ.Q, ∀ a, a ∈ E ↔ σ.projective_point_field_condition a := by
  refine ⟨{ carrier := {a | σ.projective_point_field_condition a}
            mul_mem' := fun {a b} ha hb => σ.projective_point_condition_of_weight_bound ha hb
              ((σ.representative_ring_identities a b 0 0).mono fun i hi E h1 h2 => by rw [hi.2.1]; exact mul_mem h1 h2)
              (σ.pair_weight_triangle_bound one_ne_zero fun O _ => by
                rw [map_one, one_mul, O.valuation.map_mul]
                exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))
            one_mem' := by simpa using σ.projective_condition_of_base_field 1
            add_mem' := fun {a b} ha hb => σ.projective_point_condition_of_weight_bound ha hb
              ((σ.representative_ring_identities a b 0 0).mono fun i hi E h1 h2 => by rw [hi.1]; exact add_mem h1 h2)
              (σ.pair_weight_triangle_bound one_ne_zero fun O _ => by
                rw [map_one, one_mul]
                refine max_le (one_le_mul (le_max_left _ _) (le_max_left _ _))
                  ((O.valuation.map_add a b).trans (max_le ?_ ?_))
                · exact le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)
                · exact le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))
            zero_mem' := by simpa using σ.projective_condition_of_base_field 0
            algebraMap_mem' := σ.projective_condition_of_base_field
            inv_mem' := fun a ha => by
              by_cases h0 : a = 0
              · simpa [h0] using σ.projective_condition_of_base_field 0
              refine σ.projective_point_condition_of_weight_bound (b := a) ha ha
                ((σ.representative_ring_identities a a 0 0).mono fun i hi E h1 _ => by rw [hi.2.2.1]; exact inv_mem h1)
                (σ.pair_weight_triangle_bound h0 fun O _ => ?_)
              have wed_100 : O.valuation a ≠ 0 := by simpa using h0
              rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ wed_100, max_comm]
              exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _) }, fun _ => Iff.rfl⟩
theorem root_valuation_le_coeff_sup {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {χ : Polynomial Ω}
    (hm : χ.Monic) {a : Ω} (h : χ.eval a = 0) :
    sup_coordinate_valuation O ![1, a] ≤ sup_coordinate_valuation O fun k : Fin (χ.natDegree + 1) => χ.coeff k := by
  set M := sup_coordinate_valuation O fun k : Fin (χ.natDegree + 1) => χ.coeff k
  have hc : ∀ k, k ≤ χ.natDegree → O.valuation (χ.coeff k) ≤ M := fun k hk =>
    Finset.le_sup (f := fun k : Fin (χ.natDegree + 1) => O.valuation (χ.coeff k)) (Finset.mem_univ ⟨k, by omega⟩)
  have h1 : 1 ≤ M := by simpa [hm.coeff_natDegree] using hc _ le_rfl
  have ha : O.valuation a ≤ M := by
    by_contra hlt
    push Not at hlt
    have ha0 : O.valuation a ≠ 0 := (lt_of_lt_of_le zero_lt_one (h1.trans hlt.le)).ne'
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at h
    obtain ⟨n, hn'⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hlead : χ.coeff (n + 1) = 1 := hn' ▸ hm.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hn', Finset.sum_range_succ, hlead, one_mul, add_eq_zero_iff_eq_neg] at h
    have hlt' : O.valuation (∑ i ∈ Finset.range (n + 1), χ.coeff i * a ^ i) < O.valuation (a ^ (n + 1)) := by
      refine Valuation.map_sum_lt _ (by simpa using ha0) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, map_pow, pow_succ]
      calc O.valuation (χ.coeff i) * O.valuation a ^ i ≤ M * O.valuation a ^ n :=
            mul_le_mul' (hc i (by omega)) (pow_le_pow_right₀ (h1.trans hlt.le) (by omega))
        _ < O.valuation a ^ n * O.valuation a := by
            rw [mul_comm]; exact mul_lt_mul_of_pos_left hlt (pow_pos (zero_lt_iff.2 ha0) n)
    rw [h, Valuation.map_neg] at hlt'
    exact lt_irrefl _ hlt'
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · simpa using h1
  · simpa using ha

theorem minpoly_degree_le_degree_mul_finrank (F : IntermediateField ℚ base_field) [FiniteDimensional ℚ F]
    {p : Polynomial base_field} (hp : p ≠ 0) (hc : ∀ k, p.coeff k ∈ F) {x : base_field} (hx : p.eval x = 0) :
    (minpoly ℚ x).natDegree ≤ p.natDegree * Module.finrank ℚ F := by
  obtain ⟨q, hq⟩ : p ∈ Polynomial.lifts (algebraMap F base_field) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩
  replace hq : q.map (algebraMap F base_field) = p := hq
  have tan_101 : q ≠ 0 := by rintro rfl; exact hp (by simpa using hq.symm)
  have h_loc_6467 : Polynomial.aeval x q = 0 := by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hx]
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨q, tan_101, h_loc_6467⟩
  have exists_weighted_homogeneous_monic_relation : (minpoly F x).natDegree ≤ p.natDegree := by
    rw [← hq, Polynomial.natDegree_map]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F x h_loc_6467) tan_101
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮x⟯ := FiniteDimensional.trans ℚ F F⟮x⟯
  have h1 := minpoly.natDegree_le (A := ℚ) (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯)
  rw [← Module.finrank_mul_finrank ℚ F F⟮x⟯, IntermediateField.adjoin.finrank hint] at h1
  have h2 : minpoly ℚ x = minpoly ℚ (⟨x, IntermediateField.mem_adjoin_simple_self F x⟩ : F⟮x⟯) := by
    convert (minpoly.algebraMap_eq (A := ℚ) (algebraMap F⟮x⟯ base_field).injective
      ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩) using 2
    rfl
  rw [h2]
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation

theorem projective_condition_of_vanishing (s : Set σ.Q) (hs : ∀ b ∈ s, σ.projective_point_field_condition b) {a : σ.Q} (ha : IsAlgebraic (adjoin base_field s) a)
    (h : σ.exists_integral_tuple_nonvanishing a = 0) : σ.projective_point_field_condition a := by
  obtain ⟨E, hE⟩ := σ.exists_small_entry_of_triangle_sum_le
  have h_le_329 : adjoin base_field s ≤ E := IntermediateField.adjoin_le_iff.2 fun b hb => (hE b).2 (hs b hb)
  set χ : Polynomial σ.Q := (minpoly (adjoin base_field s) a).map (algebraMap (adjoin base_field s) σ.Q) with hχ
  have hm : χ.Monic := (minpoly.monic ha.isIntegral).map _
  have scaled_root_bound : χ.eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have h_loc_16179 : ∀ n, χ.coeff n ∈ adjoin base_field s := fun n => by
    rw [hχ, Polynomial.coeff_map]
    exact SetLike.coe_mem _
  have h_loc_18716 : ∀ k : Fin (χ.natDegree + 1), σ.projective_point_field_condition (χ.coeff k) := fun k => (hE _).1 (h_le_329 (h_loc_16179 k))
  obtain ⟨⟨d, hd⟩, -, -, hfin⟩ := σ.eventually_bounded_projective_degree (fun k : Fin (χ.natDegree + 1) => χ.coeff k) h_loc_18716
  refine ⟨⟨χ.natDegree * d, ?_⟩, h, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := σ.eventually_coeff_eq_representative χ
    have hn : χ.natDegree ≠ 0 := by
      intro h0
      rw [hm.natDegree_eq_zero] at h0
      simp [h0] at scaled_root_bound
    filter_upwards [hP, hd, hPe a, σ.representative_ring_identities 0 0 0 0] with i hPi hdi five_dimensional_bracket h0
    have eva_108 : P i ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := (translated_modular_norm.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).fin
    refine (minpoly_degree_le_degree_mul_finrank
      (translated_modular_norm.gen fun k : Fin (χ.natDegree + 1) => σ.rep (χ.coeff k) i).F eva_108 (fun k => ?_) ?_).trans
      (by rw [hPi.1, hdi])
    · rcases hPi.2 k with ⟨hk, -⟩ | ⟨hk, hk'⟩
      · rw [hk]
        exact zero_mem _
      · rw [hk']
        have := Polynomial.le_natDegree_of_mem_supp k hk
        exact translated_modular_norm.coordinate_mem_generated_field (fun j : Fin (χ.natDegree + 1) => σ.rep (χ.coeff j) i) ⟨k, by omega⟩
    · rw [← five_dimensional_bracket.1, scaled_root_bound]
      exact h0.2.2.2.2.2.2 rfl
  · have := σ.weight_le_of_valuation_le ![1, a] (fun k : Fin (χ.natDegree + 1) => χ.coeff k) (by simp) 1 1 one_ne_zero
      fun O _ => by simpa using root_valuation_le_coeff_sup O hm scaled_root_bound
    simp only [Nat.cast_one, one_mul] at this
    exact ne_top_of_le_ne_top hfin this
theorem minpoly_degree_le_of_sum_eq_zero {D : ℕ} (K : IntermediateField ℚ base_field) [FiniteDimensional ℚ K]
    (c : ℕ → base_field) (hc : ∀ n ≤ D, c n ∈ K) (h0 : ∃ n ≤ D, c n ≠ 0) {x : base_field}
    (hx : ∑ n ∈ Finset.range (D + 1), c n * x ^ n = 0) :
    (minpoly ℚ x).natDegree ≤ D * Module.finrank ℚ K := by
  classical
  set c' : ℕ → K := fun n => if h : n ≤ D then ⟨c n, hc n h⟩ else 0 with hc'
  set q : Polynomial K := ∑ n ∈ Finset.range (D + 1), Polynomial.C (c' n) * Polynomial.X ^ n with hq
  have hcoeff : ∀ m, q.coeff m = if m ∈ Finset.range (D + 1) then c' m else 0 := by
    intro m
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  obtain ⟨n₀, hn₀, h_arg_4766⟩ := h0
  have tan_101 : q ≠ 0 := by
    intro h
    have := hcoeff n₀
    rw [h, Polynomial.coeff_zero] at this
    have h' := congrArg (fun y : K => (y : base_field)) this
    exact h_arg_4766 (by simpa [hc', hn₀, Nat.lt_succ_of_le hn₀] using h'.symm)
  have h_loc_6467 : Polynomial.aeval x q = 0 := by
    rw [← hx, hq, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h_le_3980 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    simp [hc', h_le_3980]
  have h_le_7266 : q.natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hint : IsIntegral K x := (show IsAlgebraic K x from ⟨q, tan_101, h_loc_6467⟩).isIntegral
  have hK : (minpoly K x).natDegree ≤ D := by
    have := minpoly.degree_le_of_ne_zero K x tan_101 h_loc_6467
    exact (Polynomial.natDegree_le_natDegree this).trans h_le_7266
  set L : IntermediateField ℚ base_field := (IntermediateField.adjoin K {x}).restrictScalars ℚ
  have hxL : x ∈ L := (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.mem_adjoin_simple_self K x)
  have hL : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K (IntermediateField.adjoin K {x}) :=
    (Module.finrank_mul_finrank ℚ K (IntermediateField.adjoin K {x})).symm
  have h_finite_55 : FiniteDimensional ℚ L := by
    refine Module.finite_of_finrank_pos ?_
    rw [hL, IntermediateField.adjoin.finrank hint]
    exact Nat.mul_pos Module.finrank_pos (minpoly.natDegree_pos hint)
  have stable_subspace_of_commuting_span := minpoly.natDegree_le (A := ℚ) (⟨x, hxL⟩ : L)
  rw [IntermediateField.minpoly_eq] at stable_subspace_of_commuting_span
  calc (minpoly ℚ x).natDegree ≤ Module.finrank ℚ L := stable_subspace_of_commuting_span
    _ = Module.finrank ℚ K * (minpoly K x).natDegree := by rw [hL, IntermediateField.adjoin.finrank hint]
    _ ≤ Module.finrank ℚ K * D := Nat.mul_le_mul_left _ hK
    _ = D * Module.finrank ℚ K := Nat.mul_comm _ _
theorem ideal_degree_of_polynomial_root {D : ℕ} (K : IntermediateField ℚ base_field) [FiniteDimensional ℚ K] (χ : Polynomial σ.Q) (h0 : χ ≠ 0)
    (hc : ∀ n, ∀ᶠ i in σ.U, σ.rep (χ.coeff n) i ∈ K) (hD : χ.natDegree ≤ D) {a : σ.Q} (h : χ.eval a = 0) :
    σ.complex_polynomial_ideal_degree_condition a (D * Module.finrank ℚ K) := by
  classical
  have hrep : ∀ b : σ.Q, ((σ.rep b : σ.I → base_field) : σ.Q) = b := fun b => Quotient.out_eq b
  have hK : ∀ᶠ i in σ.U, ∀ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i ∈ K :=
    (Filter.eventually_all_finset _).2 fun n _ => hc n
  have hlead : ∀ᶠ i in σ.U, σ.rep (χ.coeff χ.natDegree) i ≠ 0 := by
    refine Ultrafilter.eventually_not.2 fun hz => ?_
    apply Polynomial.leadingCoeff_ne_zero.2 h0
    rw [Polynomial.leadingCoeff, ← hrep (χ.coeff χ.natDegree)]
    exact Filter.Germ.coe_eq.2 hz
  have hsum : ((fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n :
      σ.I → base_field) : σ.Q) = ((0 : σ.I → base_field) : σ.Q) := by
    have e : (fun i => ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) i * σ.rep a i ^ n) =
        ∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n := by
      ext i
      simp [Finset.sum_apply]
    have h2 : ((∑ n ∈ Finset.range (D + 1), σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → base_field) : σ.Q) =
        ∑ n ∈ Finset.range (D + 1), ((σ.rep (χ.coeff n) * σ.rep a ^ n : σ.I → base_field) : σ.Q) :=
      map_sum (Filter.Germ.coeRingHom (σ.U : Filter σ.I)) _ _
    rw [e, h2]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow, hrep]
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), h]
    rfl
  filter_upwards [hK, hlead, Filter.Germ.coe_eq.1 hsum] with i h_loc_7226 hli five_dimensional_bracket
  refine minpoly_degree_le_of_sum_eq_zero K (fun n => σ.rep (χ.coeff n) i)
    (fun n hn => h_loc_7226 n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨_, hD, hli⟩ five_dimensional_bracket

end RationalUltrascale

end
end ValuedFieldExtensions_6
