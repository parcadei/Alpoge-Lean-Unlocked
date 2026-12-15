module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace is_discrete_place

private theorem exceptional_mono_1 {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : Exceptional_1 e t)
    (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem finite_bounded_int_mv_polynomials (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | Bounded_1 e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, Bounded_1 e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, Bounded_1 e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' h_le_7456 h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' h_le_7456 m h')]

private theorem exists_bounded_polynomial_parameter (h_loc_16078 : adapted_derivation_basis) {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) : ∃ g, 𝒜.Pol_100 g := by
  choose e he using fun i j => (h_loc_16078 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => exceptional_mono_1 (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem exists_exceptional_closed_subset (h_ne_zero_1173 : local_number_field_condition) {k : Type} [Field k] [NumberField k] (V : ProperIntegralVariety k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → Bounded_1 e H → is_unit_at x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, int_109, h⟩ := (h_ne_zero_1173 k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ Bounded_1 e H})
    (((finite_bounded_int_mv_polynomials n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, int_109, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem exists_adjoin_linear_combination {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, formal_series_relation x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ formal_series_relation x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, formal_series_relation x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (mem_germ_range_iff hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (mem_germ_range_iff hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (from_spec_mem_affine_open hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (local_relation_iff_clear_denominator hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F)

private theorem formal_series_relation_aeval_and_value {ι : Type} (y : ι → V.K) (hy : ∀ i, formal_series_relation P.pt (y i))
    (H : MvPolynomial ι ℤ) : formal_series_relation P.pt (MvPolynomial.aeval y H) ∧
      P.value_1 (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.value_1 ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ formal_relation_constant _ _, ?_⟩
    rw [h, P.stalk_closed_point_to_apply]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.value_derivation_add hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing_1 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.theta_eq_base_mul_eval hp.1 (hy i), hp.2]
    exact ⟨(localRing_1 P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem value_one_1 : P.value_1 1 = 1 := by
  have h := P.stalk_closed_point_to_apply 1
  rwa [map_one, map_one] at h

private theorem function_field_specialization {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, formal_series_relation P.pt (f j)) :
    formal_series_relation P.pt (∑ j ∈ s, f j) ∧ P.value_1 (∑ j ∈ s, f j) = ∑ j ∈ s, P.value_1 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.stalk_closed_point_to_apply 0
    rw [map_zero, map_zero] at h
    exact ⟨(localRing_1 P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.value_derivation_add (hf j) ih.1, ih.2]
    exact ⟨(localRing_1 P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F]
include hPL

private theorem place_norm_one (w : Place_1 F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem place_norm_zero (w : Place_1 F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem norm_homogeneous_sum_le (w : Place_1 F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [place_norm_zero hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have h_loc_114 := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (h_loc_114.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem bound_one (w : Place_1 F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem place_bound_pow (w : Place_1 F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using bound_one hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem place_bound_mono_of_dvd_1 (w : Place_1 F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem positive_and_log_error_le {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (h_loc_19997 : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (height_linear_forms_le : S * y ≤ β) (hei_109 : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have h_le_3246 : 1 ≤ β₂ ^ M := one_le_pow₀ h_loc_19997
  have h_loc_1176 : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left h_loc_1176 hy.le
  refine ⟨hS, ?_⟩
  have exh_100 : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log h_loc_1176 height_linear_forms_le
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' h_loc_1176.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact hei_109)
  have h_le_5855 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_loc_14898 : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg h_loc_19997)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, exh_100]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem exists_local_reconstruction_chart {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.local_reconstruction_condition P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.value_1 (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.value_1 (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem local_height_scale_bound (hPL : AbsoluteValueExtensionLaws) {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.local_model) {M : ℕ} (σ : Fin M → V.K) (P : V.FieldValuedPoint F) (w : Place_1 F)
    (a : V.K) (c : Fin M → V.K) (ScaleDominates : ℕ+) (hσ : ∀ j, formal_series_relation P.pt (σ j)) (ha : is_unit_at P.pt a)
    (hc : ∀ j, formal_series_relation P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.value_1 a))| ≤ Real.log (w.bound ScaleDominates))
    (height_linear_forms_le : ∀ j, w.norm (P.value_1 (σ j * a)) ≤ w.bound ScaleDominates) (hcb : ∀ j, w.norm (P.value_1 (c j)) ≤ w.bound ScaleDominates) :
    0 < ⨆ j, w.norm (P.value_1 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value_1 (σ j)))| ≤ Real.log (w.bound (2 ^ M * ScaleDominates ^ 3)) := by
  have exists_bihomogeneous_coordinates := (hPL F).1 w
  have hβ : 1 ≤ w.bound ScaleDominates := ((hPL F).2.1 w ScaleDominates 1).1
  have h_loc_19997 : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.value_1 a ≠ 0 := P.value_ne_zero_iff_is_unit_at_1.2 ha
  have hy : 0 < w.norm (P.value_1 a) :=
    lt_of_le_of_ne (exists_bihomogeneous_coordinates (P.value_1 a) 0).2.2.1 (fun h => hy0 ((exists_bihomogeneous_coordinates (P.value_1 a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.value_1 (σ j * a)) = w.norm (P.value_1 (σ j)) * w.norm (P.value_1 a) := fun j => by
    rw [P.theta_eq_base_mul_eval (hσ j) ha.2.1, (exists_bihomogeneous_coordinates _ _).1]
  have h_le_2559 : ∀ j, w.norm (P.value_1 (σ j)) ≤ ⨆ j, w.norm (P.value_1 (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.value_1 (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.value_1 (σ j)) := Real.iSup_nonneg fun j => (exists_bihomogeneous_coordinates _ 0).2.2.1
  have h_loc_20714 : (⨆ j, w.norm (P.value_1 (σ j))) * w.norm (P.value_1 a) ≤ w.bound ScaleDominates :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ height_linear_forms_le j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have hei_109 : 1 ≤ w.bound 2 ^ M * (w.bound ScaleDominates * ((⨆ j, w.norm (P.value_1 (σ j))) * w.norm (P.value_1 a))) := by
    have hreg : ∀ j, formal_series_relation P.pt (c j * (σ j * a)) :=
      fun j => (localRing_1 P.pt).mul_mem (hc j) ((localRing_1 P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (function_field_specialization P Finset.univ _ hreg).2
    rw [hsum, value_one_1] at h1
    have h2 := norm_homogeneous_sum_le hPL w Finset.univ (fun j => P.value_1 (c j * (σ j * a)))
      (w.bound ScaleDominates * ((⨆ j, w.norm (P.value_1 (σ j))) * w.norm (P.value_1 a))) (fun j _ => by
        rw [P.theta_eq_base_mul_eval (hc j) ((localRing_1 P.pt).mul_mem (hσ j) ha.2.1), (exists_bihomogeneous_coordinates _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (h_le_2559 j) hy.le)
          (mul_nonneg (exists_bihomogeneous_coordinates _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, place_norm_one hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := positive_and_log_error_le hy hβ h_loc_19997 hl h_loc_20714 hei_109
  rw [((hPL F).2.1 w _ _).2.1, place_bound_pow hPL w, place_bound_pow hPL w]
  exact h

private theorem log_sup_norm_approximation (hPL : AbsoluteValueExtensionLaws) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : Place_1 F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have exists_bihomogeneous_coordinates := hPL F
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : Place_1 F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, place_norm_zero hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 eventually_eq_of_equal_invariants)
  have h_finite_95 : (Function.support fun w : Place_1 F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : Place_1 F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (exists_bihomogeneous_coordinates.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, place_norm_zero hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove eventually_eq_of_equal_invariants (hno eventually_eq_of_equal_invariants hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have lie_103 : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (exists_bihomogeneous_coordinates.2.2.1 _ lie_103).1
  have h_mem_1702 : ∀ w : Place_1 F, w ∉ {w : Place_1 F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [Place_1.bound, hw]
  set d : Place_1 F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have h_loc_15222 : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [h_mem_1702 w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have h_le_1937 : (Function.support fun w : Place_1 F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (h_mem_1702 w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : Place_1 F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset h_loc_15222) h_finite_95]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← exists_bihomogeneous_coordinates.2.2.2.1 N, finsum_eq_sum_of_support_subset _ h_loc_15222, finsum_eq_sum_of_support_subset _ h_le_1937]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [exists_bihomogeneous_coordinates.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have h_le_5243 : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end is_discrete_place

open is_discrete_place in
theorem discrete_place_condition : is_discrete_place := by
  intro hPL h_loc_3018 h_loc_16078 h_loc_24806 h_le_4505 h_ne_zero_1173 G hBC k _ _ V A l M σ hl hσ h_arg_728
  obtain ⟨q, s, 𝒜, eva_108, hA⟩ := h_loc_3018 k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := exists_bounded_polynomial_parameter h_loc_16078 𝒜
  have h_loc_11484 : ∀ x, x ∉ A.log_has_finite_support_of_finite_ne_one → is_unit_at x (A.eqn x) := fun x hx => not_not.1 hx
  have hlo_102 : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.cartier_eqn_ne_zero x
    field_simp
  have h_loc_16077 : ∀ i j, ∀ x ∈ (𝒜.U i).1, formal_series_relation x (σ j * a i) := fun i j x hx => by
    rw [hlo_102 i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (localRing_1 x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ formal_series_relation x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := h_arg_728 x
    have h := hj.mul (ha i x hx)
    rw [← hlo_102 i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have shear_error_le_max : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, formal_series_relation x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := eva_108 i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact exists_adjoin_linear_combination (𝒜.U i).2 (fun j => σ j * a i) (h_loc_16077 i) (hunit i)
  choose c hc h_le_7693 using shear_error_le_max
  choose exists_symplectic_action_with_shift hN1 using fun i => h_le_4505 k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.exists_derivation_test_family i)
    (counting_profile_condition_factorial (G g))
  choose N2 hN2 using fun i j => h_loc_24806 k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.exists_derivation_test_family i _).1 (h_loc_16077 i j))
    (counting_profile_condition_factorial (G g))
  choose integral_block_form size_le_theta_pow using fun i j => h_loc_24806 k V (Fin s) (𝒜.t i) (c i j) ((𝒜.exists_derivation_test_family i _).1 (hc i j))
    (counting_profile_condition_factorial (G g))
  obtain ⟨ScaleDominates, h_le_2509⟩ : ∃ ScaleDominates : ℕ+, ScaleDominates = ∏ i, (exists_symplectic_action_with_shift i * ∏ j, (N2 i j * integral_block_form i j)) := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : ∀ i, exists_symplectic_action_with_shift i ∣ ScaleDominates := fun i => h_le_2509 ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => exists_symplectic_action_with_shift i * ∏ j, (N2 i j * integral_block_form i j)) (Finset.mem_univ i))
  have h_loc_7721 : ∀ i j, N2 i j * integral_block_form i j ∣ ScaleDominates := fun i j => h_le_2509 ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * integral_block_form i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => exists_symplectic_action_with_shift i * ∏ j, (N2 i j * integral_block_form i j)) (Finset.mem_univ i)))
  obtain ⟨rational_matrix_subspace_power_bounds, map_zeta_ratio, h_arg_12251⟩ := (h_ne_zero_1173 k V).2.1 A
  obtain ⟨special_linear_polynomial_differential_condition, h_loc_23581, h_arg_807⟩ := exists_exceptional_closed_subset h_ne_zero_1173 V 𝒜.τ 𝒜.independent (G g)
  let polynomial_identity_property_1 : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, polynomial_identity_property_1 i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := eva_108 i
    have hx' : x ∈ (polynomial_identity_property_1 i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, int_109, h_le_6929⟩ := (h_ne_zero_1173 k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim rational_matrix_subspace_power_bounds fun o' => o'.elim special_linear_polynomial_differential_condition polynomial_identity_property_1) (by rintro (_ | _ | i); exacts [map_zeta_ratio, h_loc_23581, hZ2 i])
  refine ⟨Z, 2 ^ M * ScaleDominates ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * ScaleDominates ^ 3 : ℕ+) : ℕ), int_109, ?_⟩
  intro F _ _ _ P h_loc_3635
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact h_loc_3635 (h_le_6929 (some (some i)) h)
  have hsupp : P.pt ∉ A.log_has_finite_support_of_finite_ne_one := fun h => h_loc_3635 (h_le_6929 none (h_arg_12251 h))
  have hgen : ¬ Exceptional_1 (G g) (P.value_1 ∘ 𝒜.τ) := by
    rintro ⟨H, h_ne_zero_173, h_loc_24104, hH⟩
    have hu := h_arg_807 P.pt (fun h => h_loc_3635 (h_le_6929 (some none) h)) H h_ne_zero_173 h_loc_24104
    have hτ : ∀ b, formal_series_relation P.pt (𝒜.τ b) :=
      fun b => (𝒜.exists_derivation_test_family 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.value_ne_zero_iff_is_unit_at_1.2 hu) ((formal_series_relation_aeval_and_value P 𝒜.τ hτ H).2.trans hH)
  have h_loc_2824 := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := h_loc_11484 _ hsupp
  have h_loc_23419 : ∀ j, formal_series_relation P.pt (σ j) := fun j => by
    have h := (localRing_1 P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.cartier_eqn_ne_zero _)] at h
  have h_loc_5752 : ∀ w : Place_1 F, 0 < ⨆ j, w.norm (P.value_1 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value_1 (σ j)))| ≤ Real.log (w.bound (2 ^ M * ScaleDominates ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := exists_local_reconstruction_chart 𝒜 P w hmem
    have hti := h_loc_2824 w i hi
    have h_loc_13370 : ∀ j, formal_series_relation P.pt (𝒜.t i j) :=
      fun j => (𝒜.exists_derivation_test_family i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : is_unit_at P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.cartier_eqn_ne_zero _)] at h
    have hpos : 0 < w.bound ScaleDominates := zero_lt_one.trans_le ((hPL F).2.1 w ScaleDominates 1).1
    refine local_height_scale_bound hPL l σ P w (a i) (c i) ScaleDominates h_loc_23419 hau (fun j => hc i j _ (hmem i)) (h_le_7693 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (place_bound_mono_of_dvd_1 hPL w (exists_normalized_moment_derivative i)))
    · exact (hN2 i j F P w h_loc_13370 hti).2.trans
        (place_bound_mono_of_dvd_1 hPL w ((dvd_mul_right _ _).trans (h_loc_7721 i j)))
    · exact (size_le_theta_pow i j F P w h_loc_13370 hti).2.trans
        (place_bound_mono_of_dvd_1 hPL w ((dvd_mul_left _ _).trans (h_loc_7721 i j)))
  exact ⟨fun w => (h_loc_5752 w).2, log_sup_norm_approximation hPL (P.value_1 ∘ σ) (l F P) _ h_loc_5752⟩

end w_arith.MonotoneChainCompleteness
