import P.SmoothHomogeneousPresentation_M33250
import P.LocalRingMulMem_M85116
import P.FinrankChartDifferentials_M11888

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem eventually_ratio_pow_mul_mem_chart (Y : ProjectiveImageCriterion k K) (b c : Fin (Y.M + 1)) {r : K} (hr : r ∈ Y.exists_chart_for_parameter_fiber b) :
    ∃ T : ℕ, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * r ∈ Y.exists_chart_for_parameter_fiber c := by
  have hq : Y.x b / Y.x c ∈ Y.exists_chart_for_parameter_fiber c := div_coordinate_mem_chart_1 Y c b
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    have : (Y.x b / Y.x c) ^ (e + 1) * (Y.x i / Y.x b) = (Y.x b / Y.x c) ^ e * (Y.x i / Y.x c) := by
      rw [pow_succ]
      field_simp
    rw [this]
    exact mul_mem (pow_mem hq e) (div_coordinate_mem_chart_1 Y c i)
  | algebraMap r => exact ⟨0, fun e _ => mul_mem (pow_mem hq e) (Subalgebra.algebraMap_mem _ r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨adjoint_translation_formula, h2⟩ := hy
    exact ⟨max T1 adjoint_translation_formula, fun e he => by
      rw [mul_add]
      exact add_mem (h1 e (le_of_max_le_left he)) (h2 e (le_of_max_le_right he))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨adjoint_translation_formula, h2⟩ := hy
    refine ⟨T1 + adjoint_translation_formula, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    have : (Y.x b / Y.x c) ^ (T1 + adjoint_translation_formula + m) * (x * y) =
        ((Y.x b / Y.x c) ^ (T1 + m) * x) * ((Y.x b / Y.x c) ^ adjoint_translation_formula * y) := by ring
    rw [this]
    exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)

private theorem subspace_closed_under_scalar_product {c : Fin (Y.M + 1)} {N : Submodule (Y.exists_chart_for_parameter_fiber c) K} {r w : K}
    (hr : r ∈ Y.exists_chart_for_parameter_fiber c) (hw : w ∈ N) : r * w ∈ N :=
  N.smul_mem ⟨r, hr⟩ hw

theorem chart_is_noetherian (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.exists_chart_for_parameter_fiber b) := by
  have : Algebra.FiniteType k (Y.exists_chart_for_parameter_fiber b) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem chart_polynomial_span_fg (b : Fin (Y.M + 1)) : (chart_polynomial_span Y₀ Y g d (b₀ b) b).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem exists_pow_smul_mem_chart_span (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b,
      ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ chart_polynomial_span Y₀ Y g d (b₀ c) c := by
  intro w hw
  have hq : Y.x b / Y.x c ∈ Y.exists_chart_for_parameter_fiber c := div_coordinate_mem_chart_1 Y c b
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with h_loc_19799
  have hρ : ρ ∈ Y.exists_chart_for_parameter_fiber b := hS.indicator_transform_mono b (pow_mem (div_coordinate_mem_chart_1 Y₀ (b₀ b) (b₀ c)) d)
  have hgen : ∀ l, projective_chart_value Y₀ g d (b₀ b) l = ρ * projective_chart_value Y₀ g d (b₀ c) l := by
    intro l
    have h1 := Y₀.x_ne (b₀ b)
    have h2 := Y₀.x_ne (b₀ c)
    simp only [projective_chart_value, h_loc_19799, div_pow]
    field_simp
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart Y b c hρ
    refine ⟨T, ?_⟩
    rw [hgen, smul_eq_mul, ← mul_assoc]
    exact subspace_closed_under_scalar_product (hT T le_rfl) (Submodule.subset_span ⟨l, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, ?_⟩
    have : (Y.x b / Y.x c) ^ (e1 + e2) • (x + y) =
        (Y.x b / Y.x c) ^ e2 * ((Y.x b / Y.x c) ^ e1 • x) +
          (Y.x b / Y.x c) ^ e1 * ((Y.x b / Y.x c) ^ e2 • y) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact add_mem (subspace_closed_under_scalar_product (pow_mem hq _) h1) (subspace_closed_under_scalar_product (pow_mem hq _) h2)
  | smul a x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart Y b c a.2
    refine ⟨e + T, ?_⟩
    have : (Y.x b / Y.x c) ^ (e + T) • (a • x) =
        ((Y.x b / Y.x c) ^ T * (a : K)) * ((Y.x b / Y.x c) ^ e • x) := by
      simp only [smul_eq_mul, Subalgebra.smul_def]; ring
    rw [this]
    exact subspace_closed_under_scalar_product (hT T le_rfl) he

private theorem exists_uniform_finset_threshold {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ T, ∀ e, T ≤ e → P i e) : ∃ T, ∀ i ∈ S, ∀ e, T ≤ e → P i e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨adjoint_translation_formula, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max T1 adjoint_translation_formula, fun i hi e he => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1 e (le_of_max_le_left he)
    · exact h2 i hi e (le_of_max_le_right he)

private theorem injective_chart_rank_bound {ι M : Type} [Finite ι] [AddCommGroup M] {b : Fin (Y.M + 1)}
    [Module (Y.exists_chart_for_parameter_fiber b) M] (N : Submodule (Y.exists_chart_for_parameter_fiber b) M) (φ : M →ₗ[Y.exists_chart_for_parameter_fiber b] (ι → K))
    (hφ : Function.Injective φ) (hN : ∀ w ∈ N, ∀ i, φ w i ∈ Y.exists_chart_for_parameter_fiber b) : N.FG := by
  have := chart_is_noetherian Y b
  let ψ : (ι → Y.exists_chart_for_parameter_fiber b) →ₗ[Y.exists_chart_for_parameter_fiber b] (ι → K) :=
    LinearMap.pi fun i => Algebra.linearMap (Y.exists_chart_for_parameter_fiber b) K ∘ₗ LinearMap.proj i
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp inferInstance).map ψ
  have := isNoetherian_of_fg_of_noetherian _ hfg
  refine Submodule.fg_of_fg_map_injective φ hφ (isNoetherian_submodule.mp this _ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun i => ⟨φ w i, hN w hw i⟩, funext fun i => rfl⟩

private theorem mem_chart_submodule_iff {b : Fin (Y.M + 1)} {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K} :
    w ∈ chart_submodule_1 Y b J ↔ (∀ a ∈ Y.exists_chart_for_parameter_fiber b, w.1 a ∈ Y.exists_chart_for_parameter_fiber b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b := Iff.rfl

private theorem mem_chart_dual_iff {b : Fin (Y.M + 1)} {N : Submodule (Y.exists_chart_for_parameter_fiber b) (polynomial_data_5 k K)}
    {ω : Module.Dual K (polynomial_data_5 k K)} : ω ∈ polynomial_dual_submodule Y b N ↔ ∀ w ∈ N, ω w ∈ Y.exists_chart_for_parameter_fiber b := Iff.rfl

private def chart_coordinate_linear_map (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) :
    polynomial_data_5 k K →ₗ[Y.exists_chart_for_parameter_fiber b] (Option (Fin (Y.M + 1)) → K) where
  toFun w o := o.elim (w.2 + w.1 (Y.x b) / Y.x b) fun i => w.1 (Y.x i / Y.x b)
  map_add' w w' := by
    funext o
    cases o with
    | none => simp [add_div]; ring
    | some i => simp
  map_smul' a w := by
    funext o
    cases o with
    | none => simp [Subalgebra.smul_def]; ring
    | some i => simp [Subalgebra.smul_def]

private theorem chart_map_injective (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) :
    Function.Injective (chart_coordinate_linear_map Y b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ i, w.1 (Y.x i / Y.x b) = 0 := fun i => congrFun hw (some i)
  have hA : Set.EqOn w.1 0 (Y.exists_chart_for_parameter_fiber b : Set K) :=
    Derivation.eqOn_adjoin (D1 := w.1) (D2 := 0) (s := Set.range fun i => Y.x i / Y.x b)
      (by rintro _ ⟨i, rfl⟩; simpa using h1 i)
  have hD : w.1 = 0 := by
    have := PrimeFieldPolynomial.fraction_ring_of_chart Y b
    ext y
    obtain ⟨x, t, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.exists_chart_for_parameter_fiber b) y
    have hx : w.1 (x : K) = 0 := by simpa using hA x.2
    have ht : w.1 (t : K) = 0 := by simpa using hA t.2
    simp [Derivation.leibniz_div, hx, ht]
  have h2 : w.2 + w.1 (Y.x b) / Y.x b = 0 := congrFun hw none
  rw [hD] at h2
  simp only [Derivation.zero_apply, zero_div, add_zero] at h2
  exact Prod.ext hD h2

theorem chart_module_fg (b : Fin (Y.M + 1)) : (chart_submodule Y₀ Y g d b₀ b).FG := by
  refine injective_chart_rank_bound _ (chart_coordinate_linear_map Y b) (chart_map_injective Y b) fun w hw o => ?_
  obtain ⟨hA, -, hE⟩ := mem_chart_submodule_iff.mp hw
  cases o with
  | none => exact hE
  | some i => exact hA _ (div_coordinate_mem_chart_1 Y b i)

theorem exists_pow_smul_mem_chart (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ chart_submodule Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ chart_submodule Y₀ Y g d b₀ c := by
  intro w hw
  obtain ⟨hA, blo_104, hE⟩ := mem_chart_submodule_iff.mp hw
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.exists_chart_for_parameter_fiber c := div_coordinate_mem_chart_1 Y c b
  have hα : Y.x c / Y.x b ∈ Y.exists_chart_for_parameter_fiber b := div_coordinate_mem_chart_1 Y b c
  set D := w.1 with h_arg_1973
  have reduce_to_relatively_closed_field : ∀ i ∈ (Finset.univ : Finset (Fin (Y.M + 1))), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) ∈ Y.exists_chart_for_parameter_fiber c := by
    intro i _
    have hi := div_coordinate_mem_chart_1 Y b i
    obtain ⟨T1, h1⟩ := eventually_ratio_pow_mul_mem_chart Y b c (mul_mem hi (hA _ hα))
    obtain ⟨adjoint_translation_formula, h2⟩ := eventually_ratio_pow_mul_mem_chart Y b c (hA _ hi)
    refine ⟨max T1 adjoint_translation_formula, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) = (Y.x b / Y.x c) ^ (e + 1) * D (Y.x i / Y.x b) -
        (Y.x b / Y.x c) ^ (e + 2) * ((Y.x i / Y.x b) * D (Y.x c / Y.x b)) := by
      rw [pow_add _ e 1, pow_add _ e 2]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact sub_mem (h2 _ (by omega)) (h1 _ (by omega))
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with h_loc_19799
  have hρ : ρ ∈ Y.exists_chart_for_parameter_fiber b := hS.indicator_transform_mono b (pow_mem (div_coordinate_mem_chart_1 Y₀ (b₀ b) (b₀ c)) d)
  have h_loc_17569 : ρ⁻¹ ∈ Y.exists_chart_for_parameter_fiber c := by
    rw [h_loc_19799, ← inv_pow, inv_div]
    exact hS.indicator_transform_mono c (pow_mem (div_coordinate_mem_chart_1 Y₀ (b₀ c) (b₀ b)) d)
  have hgen : ∀ l, projective_chart_value Y₀ g d (b₀ c) l = projective_chart_value Y₀ g d (b₀ b) l / ρ := by
    intro l
    have := Y₀.x_ne (b₀ b)
    have := Y₀.x_ne (b₀ c)
    simp only [projective_chart_value, h_loc_19799, div_pow]
    field_simp
  have h_loc_11472 : ρ ≠ 0 := pow_ne_zero _ (div_ne_zero (Y₀.x_ne _) (Y₀.x_ne _))
  have weighted_and_affine_bounds : ∀ l ∈ (Finset.univ : Finset (Fin s)), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (projective_chart_value Y₀ g d (b₀ c) l) ∈ chart_polynomial_span Y₀ Y g d (b₀ c) c := by
    intro l _
    have hfb : projective_chart_value Y₀ g d (b₀ b) l ∈ chart_polynomial_span Y₀ Y g d (b₀ b) b :=
      Submodule.subset_span ⟨l, rfl⟩
    have hfc : projective_chart_value Y₀ g d (b₀ c) l ∈ chart_polynomial_span Y₀ Y g d (b₀ c) c :=
      Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨e1, he1⟩ := exists_pow_smul_mem_chart_span hS b c _ (blo_104 _ hfb)
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart Y b c (hA _ hρ)
    refine ⟨max e1 T, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (projective_chart_value Y₀ g d (b₀ c) l) =
        ρ⁻¹ * ((Y.x b / Y.x c) ^ (e - e1) *
          ((Y.x b / Y.x c) ^ e1 • D (projective_chart_value Y₀ g d (b₀ b) l))) -
        ((Y.x b / Y.x c) ^ e * D ρ * ρ⁻¹) * projective_chart_value Y₀ g d (b₀ c) l := by
      rw [smul_eq_mul, ← mul_assoc ((Y.x b / Y.x c) ^ (e - e1)), ← pow_add,
        Nat.sub_add_cancel (le_of_max_le_left he), hgen, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [this]
    exact sub_mem (subspace_closed_under_scalar_product h_loc_17569 (subspace_closed_under_scalar_product (pow_mem hq _) he1))
      (subspace_closed_under_scalar_product (mul_mem (hT e (le_of_max_le_right he)) h_loc_17569) hfc)
  have absolute_value_bound_of_fg : ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) ∈ Y.exists_chart_for_parameter_fiber c := by
    obtain ⟨T1, h1⟩ := eventually_ratio_pow_mul_mem_chart Y b c hE
    obtain ⟨adjoint_translation_formula, h2⟩ := eventually_ratio_pow_mul_mem_chart Y b c (hA _ hα)
    refine ⟨max T1 adjoint_translation_formula, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) =
        (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x b) / Y.x b) +
          (Y.x b / Y.x c) ^ (e + 1) * D (Y.x c / Y.x b) := by
      rw [pow_add _ e 1]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact add_mem (h1 _ (le_of_max_le_left he)) (h2 _ (by omega))
  obtain ⟨root_coroot_compatibility_3, h_mem_380⟩ := exists_uniform_finset_threshold _ _ reduce_to_relatively_closed_field
  obtain ⟨integer_matrix_family_condition, h_loc_17789⟩ := exists_uniform_finset_threshold _ _ weighted_and_affine_bounds
  obtain ⟨aeval_congruence_differentiability_condition, h_lt_1099⟩ := absolute_value_bound_of_fg
  obtain ⟨E, h_loc_3274, h_loc_9518, h_loc_9028⟩ : ∃ E, root_coroot_compatibility_3 ≤ E ∧ integer_matrix_family_condition ≤ E ∧ aeval_congruence_differentiability_condition ≤ E :=
    ⟨max root_coroot_compatibility_3 (max integer_matrix_family_condition aeval_congruence_differentiability_condition), by omega, by omega, by omega⟩
  have h_loc_13737 : ∀ a ∈ Y.exists_chart_for_parameter_fiber c, (Y.x b / Y.x c) ^ E * D a ∈ Y.exists_chart_for_parameter_fiber c := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h_mem_380 i (Finset.mem_univ _) E h_loc_3274
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : (Y.x b / Y.x c) ^ E * D (x * y) =
          x * ((Y.x b / Y.x c) ^ E * D y) + y * ((Y.x b / Y.x c) ^ E * D x) := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have h_mem_999 : ∀ h ∈ chart_polynomial_span Y₀ Y g d (b₀ c) c,
      (Y.x b / Y.x c) ^ E * D h ∈ chart_polynomial_span Y₀ Y g d (b₀ c) c := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact h_loc_17789 l (Finset.mem_univ _) E h_loc_9518
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx' hx =>
      have : (Y.x b / Y.x c) ^ E * D (r • x) =
          (r : K) * ((Y.x b / Y.x c) ^ E * D x) + ((Y.x b / Y.x c) ^ E * D r) * x := by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (subspace_closed_under_scalar_product r.2 hx) (subspace_closed_under_scalar_product (h_loc_13737 _ r.2) hx')
  refine ⟨E, mem_chart_submodule_iff.mpr ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩⟩
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using h_loc_13737 a ha
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using h_mem_999 h hh
  · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, ← mul_add]
    exact h_lt_1099 E h_loc_9028

theorem chart_forms_fg [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) :
    (formsOn_1 Y₀ Y g d b₀ b).FG := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.exists_chart_for_parameter_fiber b)
  obtain ⟨z, a, l, hloc⟩ := hS.exists_chart_denominator_outside_prime b ⟨m, hm.isPrime⟩ hm
  obtain ⟨D, v, -, -, -, -, ht, -⟩ :=
    exists_local_coordinate_derivations_1 hS.trdeg hloc
  choose t exc_101 ht using ht
  have htne : ∀ j, (t j : K) ≠ 0 := fun j h => exc_101 j (by
    rw [show t j = 0 from Subtype.ext h]
    exact Submodule.zero_mem _)
  let φ : Module.Dual K (polynomial_data_5 k K) →ₗ[Y.exists_chart_for_parameter_fiber b] (Fin (n + 1) → K) :=
    { toFun := fun ω j => ω ((t j : K) • v j)
      map_add' := fun ω ω' => by funext j; simp [mul_add]
      map_smul' := fun r ω => by funext j; simp [Subalgebra.smul_def, mul_left_comm] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    refine v.ext fun j => ?_
    have h := congrFun hω j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, Pi.zero_apply] at h
    simpa [htne j] using h
  exact injective_chart_rank_bound _ φ hφ fun ω hω j => (mem_chart_dual_iff.mp hω) _ (ht j)

theorem exists_pow_smul_mem_chart_forms (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ ω ∈ formsOn_1 Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • ω ∈ formsOn_1 Y₀ Y g d b₀ c := by
  intro ω hω
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.exists_chart_for_parameter_fiber c := div_coordinate_mem_chart_1 Y c b
  have key : ∀ w ∈ chart_submodule Y₀ Y g d b₀ c,
      ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * ω w ∈ Y.exists_chart_for_parameter_fiber c := by
    intro w hw
    obtain ⟨e1, he1⟩ := exists_pow_smul_mem_chart hS c b w hw
    have ha : (Y.x c / Y.x b) ^ e1 * ω w ∈ Y.exists_chart_for_parameter_fiber b := by
      simpa [map_smul] using (mem_chart_dual_iff.mp hω) _ he1
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart Y b c ha
    refine ⟨T, fun e he => ?_⟩
    have h := hT (e + e1) (by omega)
    have : (Y.x b / Y.x c) ^ (e + e1) * ((Y.x c / Y.x b) ^ e1 * ω w) =
        (Y.x b / Y.x c) ^ e * ω w := by
      rw [pow_add, mul_assoc, ← mul_assoc ((Y.x b / Y.x c) ^ e1), ← mul_pow,
        div_mul_div_cancel₀ hc, div_self hb, one_pow, one_mul]
    rwa [this] at h
  obtain ⟨G, hG⟩ := chart_module_fg (Y₀ := Y₀) (g := g) (d := d) (b₀ := b₀) c
  obtain ⟨T, hT⟩ := exists_uniform_finset_threshold G
    (fun w e => (Y.x b / Y.x c) ^ e * ω w ∈ Y.exists_chart_for_parameter_fiber c)
    fun w hw => key w (hG ▸ Submodule.subset_span hw)
  refine ⟨T, mem_chart_dual_iff.mpr fun w hw => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT x hx T le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem r.2 hx

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
