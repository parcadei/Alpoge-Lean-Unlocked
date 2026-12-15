module
public import P.ExplicitInequalities_M28577
public import P.IsIntegralMonoBase_M19023

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds.HeightTransfer_1

private theorem lt_prime_power_window {G : ℕ → ℕ} (h : Num_100 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem growth_iterate_monotone {G : ℕ → ℕ} (h : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (lt_prime_power_window h b).le hij

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem is_integral_of_subalgebra_inclusion_1 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem is_integral_of_mem_subalgebra_3 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem log_deriv_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem log_deriv_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem log_deriv_neg (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem derivation_div_log_formula {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem deriv_inv_eq_neg_mul_log_deriv {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem local_valuation_condition_of_lift : local_valuation_of_lift_and_global_bounds := by
  classical
  intro G G' hL exists_bihomogeneous_coordinates global_valuation_condition_holds_1 factor E _ O g γ ι _ c ξ R hQ extended_function_family trace_bound_of_entry_bounds hR
  obtain ⟨alg_size_arithmetic, -⟩ := exists_bihomogeneous_coordinates
  have hlo_168 := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (growth_iterate_monotone hlo_168 hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, Alg_102 k E.y a → Alg_102 k E.y b →
      Alg_102 (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (alg_size_arithmetic E (G k) a (-b) (alg_111 (lt_prime_power_window hlo_168 k).le ha)
      (alg_size_arithmetic E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | Alg_102 (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have h_finite_41 : B.Finite :=
    (global_valuation_condition_holds_1 E (G g) (extended_function_family.1.trans (lt_prime_power_window hlo_168 g).le)).1.subset fun b hb => hb.1
  have h_loc_6961 : (0 : E.K) ∈ B :=
    ⟨zero_alg_of_size _ (Nat.one_le_of_lt (lt_prime_power_window hlo_168 g)), isAlgebraic_zero⟩
  obtain ⟨α, h_loc_24293, h_arg_200⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) h_finite_41 ⟨0, h_loc_6961⟩
  have eva_108 : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    trace_bound_of_entry_bounds (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := eva_108 α h_loc_24293.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with h_arg_5195
  have h_mem_2136 : ∀ b, r b ∈ O := fun b => by
    simp only [h_arg_5195]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have analytic_polynomial_condition_of_special_linear := eva_108 b hb.2
    simp only [h_arg_5195]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero analytic_polynomial_condition_of_special_linear hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (h_arg_200 b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have wed_100 := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at wed_100; exact zero_ne_one wed_100, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, wed_100, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ Alg_102 g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have h_finite_95 : S.Finite :=
    (((global_valuation_condition_holds_1 E g extended_function_family.1).1.subset fun s hs => hs.2.1).union (h_finite_41.image _)).union (h_finite_41.image _)
  have h_mem_2040 : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact h_mem_2136 b
    · exact (hunit b hb).2.1
  obtain ⟨h_arg_10736, h_loc_7541, -, h_loc_13804⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, h_loc_24293.2,
    alg_111 (hG 3 (by norm_num))
      (hsub (alg_111 (lt_prime_power_window hlo_168 g).le (extended_function_family.2.2 none)) h_loc_24293.1),
    h_arg_10736.sup (Subalgebra.fg_def.2 ⟨S, h_finite_95, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => h_loc_7541 x hx) (Algebra.adjoin_le h_mem_2040)
    exact fun x hx => hle hx
  · exact fun s hs log_height_le_of_size_bound h_loc_7349 => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, log_height_le_of_size_bound, h_loc_7349⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨integral_matrix_cast_eq, hqz⟩ := hD none
  obtain ⟨h_mem_2035, h_le_6475⟩ := h_loc_13804 D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have h_le_1333 : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    is_integral_of_mem_subalgebra_3 (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have compatible_residue_maps : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact h_le_1333 integral_matrix_cast_eq
  have normalized_differential_coordinate_relations : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    is_integral_of_subalgebra_inclusion_1 hle (h_le_6475 (b - α) (hb.2.isIntegral.sub h_loc_24293.2.isIntegral).isAlgebraic
      (alg_111 (hG 3 (by norm_num)) (hsub hb.1 h_loc_24293.1)))
  have h_loc_9630 : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [h_arg_5195]
      split_ifs with h
      · exact Or.inl (derivation_div_log_formula D hz)
      · exact Or.inr (derivation_div_log_formula D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (is_integral_of_mem_subalgebra_3 hrR).mul ((normalized_differential_coordinate_relations b hb).sub compatible_residue_maps)
    · exact (is_integral_of_mem_subalgebra_3 hrR).mul (compatible_residue_maps.sub (normalized_differential_coordinate_relations b hb))
  have matrix_index_condition : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (h_loc_9630 b hb).neg.mul (is_integral_of_mem_subalgebra_3 (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have WittCoordinateLift : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, log_deriv_mul D hz hu0]
      exact compatible_residue_maps.add (matrix_index_condition b hb)
    · rw [hfac, log_deriv_mul D (neg_ne_zero.mpr hde) hu0, log_deriv_neg]
      exact (normalized_differential_coordinate_relations b hb).add (matrix_index_condition b hb)
  have key : ∀ f ∈ gen c, Alg_102 g E.y f → IsIntegral R' (D f / f) := by
    intro f hf pairing_sub_left
    by_cases eq_zero_of_rat_mul_integral : f = 0
    · rw [eq_zero_of_rat_mul_integral, div_zero]
      exact isIntegral_zero
    obtain ⟨a, RationalSymplecticTransport, n, hfeq, h_loc_20058, is_unit_of_invertible_change, h_arg_4681, hroots⟩ := factor E g γ c f extended_function_family hf eq_zero_of_rat_mul_integral pairing_sub_left
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact eq_zero_of_rat_mul_integral (by rw [hfeq, zero_mul])
    have height_bound_prod : ∀ s ⊆ RationalSymplecticTransport, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have h_le_1937 : b ∈ B := ⟨h_loc_20058.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (eva_108 b h_le_1937.2)
        rw [Finset.prod_insert hbs, log_deriv_mul D hx0 hP0, log_deriv_zpow D (eva_108 b h_le_1937.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (WittCoordinateLift b h_le_1937)) hP⟩
        simpa using h_le_1333 (n b)
    obtain ⟨hP0, hP⟩ := height_bound_prod RationalSymplecticTransport subset_rfl
    rw [hfeq, log_deriv_mul D ha0 hP0]
    exact (is_integral_of_subalgebra_inclusion_1 hle (h_le_6475 a h_arg_4681 (alg_111 (hG 1 (by norm_num)) is_unit_of_invertible_change))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (integral_deriv_of_mem_adjoin R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨is_integral_of_mem_subalgebra_3 (hle hs), is_integral_of_subalgebra_inclusion_1 hle (h_mem_2035 s hs)⟩
  refine ⟨is_integral_of_mem_subalgebra_3 (hSR s hs), ?_⟩
  rcases hs with (⟨aev_102, log_height_le_of_size_bound, h_loc_7349⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (is_integral_of_mem_subalgebra_3 (hSR s (Or.inl (Or.inl ⟨aev_102, log_height_le_of_size_bound, h_loc_7349⟩)))).mul (key s aev_102 log_height_le_of_size_bound)
  · exact h_loc_9630 b hb
  · rw [deriv_inv_eq_neg_mul_log_deriv D (hunit b hb).1]
    exact (is_integral_of_mem_subalgebra_3 (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (matrix_index_condition b hb)

end w_arith.log_derivative_unit_det_criterion
