module
public import P.PrimeExtensionTransportCondition_M03149

@[expose] public section

namespace w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.valued_extension_condition_1
open NumberField Filter bombieri_lang_height_hypothesis directional_derivative_nonneg_criterion Matrix

theorem exists_nonzero_maximal_minor {K : Type} [Field K] {r s : ℕ} (N : Matrix (Fin r) (Fin s) K)
    (hN : LinearIndependent K N) : ∃ J : Fin r → Fin s, (N.submatrix id J).det ≠ 0 := by
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ : ∃ (κ : Type) (a : κ → Fin s), Function.Injective a ∧
      Submodule.span K (Set.range (N.col ∘ a)) = Submodule.span K (Set.range N.col) ∧
      LinearIndependent K (N.col ∘ a) := exists_linearIndependent' K N.col
  have height_bihomogeneous_le : LinearIndependent K N.row := hN
  have hrank : N.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card height_bihomogeneous_le, Fintype.card_fin]
  have htop : Submodule.span K (Set.range N.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [commuting_matrix_polynomial_relation, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (N.submatrix id (a ∘ e)).col := by
    have := hli.comp e e.injective
    convert this using 1
    funext k x
    rfl
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

theorem linear_independent_derivation_rows {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) (expansion : arithmetic_field_extension_condition) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (wed_100 : X.SeparatedBasisData v) :
    LinearIndependent X.K (Matrix.of fun a j => v a (X.T j)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h_loc_15359 : ∀ x, (∑ a, g a • v a) x = ∑ a, g a * v a x := fun x => by
    rw [show (∑ a, g a • v a) x = Derivation.coeFnAddMonoidHom (∑ a, g a • v a) x from rfl, map_sum,
      Finset.sum_apply]
    simp [Derivation.smul_apply]
  have hE := expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (∑ a, g a • v a)
    (fun x hx => by rw [h_loc_15359]; exact Finset.sum_eq_zero fun a _ => by rw [wed_100.1 a x hx, mul_zero])
  have h0 : ∑ a, g a • v a = 0 := by
    rw [hE]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.zero_apply] at hj
    rw [h_loc_15359, hj, zero_smul]
  exact Fintype.linearIndependent_iff.1 wed_100.2 g h0

theorem log_deriv_one_add {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t) / (1 + t) = t / (1 + t) * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add]
  field_simp

theorem log_deriv_one_add_inv {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t⁻¹) / (1 + t⁻¹) = -(1 + t)⁻¹ * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
  have h : 1 + t⁻¹ = (1 + t) / t := by field_simp; ring
  rw [h]
  field_simp

theorem jacobian_eq_prod_mul_of_log_deriv {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (f g c : Fin r → K) (h : ∀ a k, v a (f k) / f k = c k * (v a (g k) / g k)) :
    der_108 v f = (∏ k, c k) * der_108 v g := by
  unfold der_108
  rw [← det_mul_row]
  congr 1
  ext a k
  simp only [of_apply, h]

theorem padic_unit_trichotomy (q : ℕ) [Fact q.Prime] {t : ℚ} (ht : t ≠ 0) :
    padicNorm q t = 1 ∨ padicNorm q (1 + t) = 1 ∨ padicNorm q (1 + t⁻¹) = 1 := by
  rcases lt_trichotomy (padicNorm q t) 1 with h | h | h
  · right; left
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h.ne'), padicNorm.one, max_eq_left h.le]
  · left; exact h
  · right; right
    have hinv : padicNorm q t⁻¹ < 1 := by
      rw [inv_eq_one_div, padicNorm.div, padicNorm.one]
      exact (div_lt_one (by linarith)).2 h
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact hinv.ne'), padicNorm.one, max_eq_left hinv.le]

theorem rational_place_norm_zero (w : Option Nat.Primes) : rational_place_norm w 0 = 0 := by
  cases w <;> simp [rational_place_norm]

theorem rational_place_norm_pos_1 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < rational_place_norm w x := by
  cases w with
  | none => simpa [rational_place_norm] using hx
  | some q =>
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (padicNorm.nonzero hx).symm
    simpa [rational_place_norm] using h

theorem det_derivation_eq_jacobian {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) :
    (Matrix.of fun a k => X.derivation_eval_quotient v (f k) a).det = X.ι (der_108 v f) := by
  rw [der_108, RingHom.map_det]
  rfl

theorem coordinate_scaling_of_prime_power_fiber {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {Φ : Finset X.K} (hΦ : X.PrimePowerFiberScaling Φ) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (i : ℕ) (w : Option Nat.Primes) (j : Fin X.s)
    (h0 : 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0)
    (h1 : 𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)))
    (h2 : 𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹) :
    ∃ c l : X.K, c ∈ Φ ∧ X.parametrization_support_condition i w c ∧ l ≠ 0 ∧ ∀ a, v a c / c = l * (v a (X.T j) / X.T j) := by
  obtain ⟨eva_108, hT⟩ := hΦ
  obtain ⟨hm0, hm1, par_101⟩ := hT j
  have ht : X.T j ≠ 0 := eva_108 _ hm0
  have mem_base_of_mem_dvr_localizations : 1 + X.T j ≠ 0 := eva_108 _ hm1
  have homogeneous_component_eq_self_1 : X.parametrization_support_condition i w (X.T j) → ∃ c l : X.K, c ∈ Φ ∧ X.parametrization_support_condition i w c ∧ l ≠ 0 ∧
      ∀ a, v a c / c = l * (v a (X.T j) / X.T j) :=
    fun h => ⟨X.T j, 1, hm0, h, one_ne_zero, fun a => (one_mul _).symm⟩
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rcases padic_unit_trichotomy (q : ℕ) h0 with h | h | h
    · refine homogeneous_component_eq_self_1 fun q' hq' _ => ?_
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (X.T j))) : ℚ) : ℝ) = 1
      rw [h]; simp
    · refine ⟨1 + X.T j, X.T j / (1 + X.T j), hm1, fun q' hq' _ => ?_, div_ne_zero ht mem_base_of_mem_dvr_localizations,
        fun a => log_deriv_one_add _ ht mem_base_of_mem_dvr_localizations⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + X.T j))) : ℚ) : ℝ) = 1
      rw [h1, h]; simp
    · refine ⟨1 + (X.T j)⁻¹, -(1 + X.T j)⁻¹, par_101, fun q' hq' _ => ?_, neg_ne_zero.2 (inv_ne_zero mem_base_of_mem_dvr_localizations),
        fun a => log_deriv_one_add_inv _ ht mem_base_of_mem_dvr_localizations⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹))) : ℚ) : ℝ) = 1
      rw [h2, h]; simp
  · push_neg at hw
    exact homogeneous_component_eq_self_1 fun q hq h_loc_22238 => absurd (hw q hq) h_loc_22238

theorem jacobian_valuation_of_parity {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {Φ : Finset X.K} {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (i : ℕ) (w : Option Nat.Primes) (house_zero_2 : 𝒮.𝔸.val i 0 = 0)
    (com_102 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → der_108 v f ≠ 0 → 𝒮.𝔸.val i (X.ι (der_108 v f)) ≠ 0)
    (hex : ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) ∧ der_108 v f ≠ 0) :
    0 < X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) ∧ der_108 v f ≠ 0 ∧
        X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w = rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) →
        rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 v f))) ≤ X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w := by
  have hvol : X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w = ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)},
      rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 v f.1))) := by
    simp only [MonicPolynomialSystem.local_derivation_bound_1, det_derivation_eq_jacobian]
  rw [hvol]
  let m : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)} → ℝ :=
    fun f => rational_place_norm w (𝒮.𝔸.val i (X.ι (der_108 v f.1)))
  haveI : Finite {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)} :=
    Finite.of_injective (fun f k => (⟨f.1 k, (f.2 k).1⟩ : Φ)) fun f g h =>
      Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, hj0⟩ := hex
  haveI : Nonempty {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)} := ⟨⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩⟩
  have hle : ∀ f, m f ≤ ⨆ f, m f := fun f => le_ciSup (Set.finite_range m).bddAbove f
  have hpos : 0 < ⨆ f, m f := (rational_place_norm_pos_1 w (com_102 pair_eq_code_of_equality (fun k => (eq_zero_of_rat_mul_integral k).1) hj0)).trans_le (hle ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩)
  obtain ⟨f1, hf1⟩ := exists_eq_ciSup_of_finite (f := m)
  refine ⟨hpos, ⟨f1.1, f1.2, fun h => ?_, hf1.symm⟩, fun f hf => hle ⟨f, hf⟩⟩
  rw [← hf1] at hpos
  simp only [m, h, map_zero, house_zero_2, rational_place_norm_zero, lt_self_iff_false] at hpos

end w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition.valued_extension_condition_1

namespace w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition
open Filter bombieri_lang_height_hypothesis directional_derivative_nonneg_criterion Matrix valued_extension_condition_1

theorem number_field_prime_condition_24 : prime_extension_of_integrality := by
  intro values expansion product 𝒮 X Φ r v hΦ wed_100
  classical
  obtain ⟨hq, -, hinv, eva_108, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨J, blo_104⟩ := exists_nonzero_maximal_minor _ (linear_independent_derivation_rows X expansion wed_100)
  have adj_101 : ∀ j, X.T j ≠ 0 := fun j => hΦ.1 _ (hΦ.2 j).1
  have h_exists_166 : der_108 v (X.T ∘ J) ≠ 0 := by
    have h : der_108 v (X.T ∘ J) =
        (∏ k, (X.T (J k))⁻¹) * ((Matrix.of fun a j => v a (X.T j)).submatrix id J).det := by
      unfold der_108
      rw [← det_mul_row]
      congr 1
      ext a k
      simp [div_eq_mul_inv, mul_comm]
    rw [h]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (adj_101 _)) blo_104
  let jac : (Fin r → Φ) → X.K := fun g => der_108 v fun k => (g k : X.K)
  let S : Finset (Fin r → Φ) := Finset.univ.filter fun g => jac g ≠ 0
  choose C hC using fun g : Fin r → Φ => 𝒮.𝔸.bounded (X.ι (jac g))
  refine ⟨∑ g ∈ S, 2 * C g, ?_⟩
  have aeval_ad_mul_vec_eq_zero_descends : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i hi
    simpa using hi
  have primrec_reindex_representation : ∀ᶠ i in 𝒮.U, ∀ g ∈ S, 𝒮.𝔸.val i (X.ι (jac g)) ≠ 0 ∧
      AbcStatement_1.ht (𝒮.𝔸.val i (X.ι (jac g))) ≤ C g * 𝒮.J i := by
    refine (Filter.eventually_all_finset S).2 fun g hg => ?_
    have hg' : jac g ≠ 0 := (Finset.mem_filter.1 hg).2
    filter_upwards [eva_108 _ ((map_ne_zero X.ι).2 hg'), hC g] with i h1 h2
    exact ⟨h1, h2⟩
  have is_term_eval : ∀ᶠ i in 𝒮.U, ∀ j, 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0 ∧
      𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹ := by
    refine Filter.eventually_all.2 fun j => ?_
    filter_upwards [eva_108 _ ((map_ne_zero X.ι).2 (adj_101 j)), 𝒮.𝔸.val_one, 𝒮.𝔸.val_add 1 (X.ι (X.T j)),
      𝒮.𝔸.val_add 1 (X.ι (X.T j))⁻¹, hinv (X.ι (X.T j))] with i h0 h1 h2 h3 h4
    refine ⟨h0, ?_, ?_⟩
    · rw [map_add, map_one, h2, h1]
    · rw [map_add, map_one, map_inv₀, h3, h1, h4]
  filter_upwards [aeval_ad_mul_vec_eq_zero_descends, primrec_reindex_representation, is_term_eval] with i h0 hS hT
  have com_102 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → der_108 v f ≠ 0 → 𝒮.𝔸.val i (X.ι (der_108 v f)) ≠ 0 :=
    fun f hf hj => (hS (fun k => ⟨f k, hf k⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).1
  have hex : ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition i w (f k)) ∧ der_108 v f ≠ 0 := by
    intro w
    choose c l hc using fun k =>
      coordinate_scaling_of_prime_power_fiber X hΦ v i w (J k) (hT (J k)).1 (hT (J k)).2.1 (hT (J k)).2.2
    refine ⟨c, fun k => ⟨(hc k).1, (hc k).2.1⟩, ?_⟩
    rw [jacobian_eq_prod_mul_of_log_deriv v c (X.T ∘ J) l fun a k => (hc k).2.2.2 a]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hc k).2.2.1) h_exists_166
  have hloc := fun w => jacobian_valuation_of_parity X v i w h0 com_102 (hex w)
  have h_mem_2091 : ∀ w, ∃ g ∈ S, X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w = rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g))) := by
    intro w
    obtain ⟨f, hf, hj, heq⟩ := (hloc w).2.1
    exact ⟨fun k => ⟨f k, (hf k).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, heq⟩
  have hfin : ∀ g ∈ S, (Function.support fun w => Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g))))).Finite :=
    fun g hg => (product _ (hS g hg).1).1
  let P : Finset (Option Nat.Primes) := S.attach.biUnion fun g => (hfin g.1 g.2).toFinset
  have hmem : ∀ g (hg : g ∈ S) w, Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g)))) ≠ 0 → w ∈ P :=
    fun g hg w hw => Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, (hfin g hg).mem_toFinset.2 hw⟩
  have hsupp : (Function.support fun w => Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w)) ⊆ P := by
    intro w hw
    obtain ⟨g, hg, heq⟩ := h_mem_2091 w
    rw [Function.mem_support, heq] at hw
    exact hmem g hg w hw
  refine ⟨fun w => hloc w, P.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc |∑ w ∈ P, Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w)|
      ≤ ∑ w ∈ P, |Real.log (X.local_derivation_bound_1 Φ (X.derivation_eval_quotient v) i w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ P, ∑ g ∈ S, |Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g))))| := by
        refine Finset.sum_le_sum fun w _ => ?_
        obtain ⟨g, hg, heq⟩ := h_mem_2091 w
        rw [heq]
        exact Finset.single_le_sum (f := fun g => |Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g))))|)
          (fun _ _ => abs_nonneg _) hg
    _ = ∑ g ∈ S, ∑ w ∈ P, |Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g))))| := Finset.sum_comm
    _ ≤ ∑ g ∈ S, 2 * C g * 𝒮.J i := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hsub : (Function.support fun w => |Real.log (rational_place_norm w (𝒮.𝔸.val i (X.ι (jac g))))|) ⊆ P := by
          intro w hw
          rw [Function.mem_support, abs_ne_zero] at hw
          exact hmem g hg w hw
        rw [← finsum_eq_sum_of_support_subset _ hsub]
        have h2 := (product _ (hS g hg).1).2.2
        have h3 := (hS g hg).2
        rw [mul_assoc]
        linarith
    _ = (∑ g ∈ S, 2 * C g) * 𝒮.J i := by rw [Finset.sum_mul]

end w_arith.V.weighted_order_bound.chart_gluing_field_extension_condition
