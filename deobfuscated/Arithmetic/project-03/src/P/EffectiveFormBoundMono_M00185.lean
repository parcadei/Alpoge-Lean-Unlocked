module
public import P.DegreeCoeffBoundVariable_M19497
public import P.SumNatAbsCoeffAddLe_M54719
public import P.BoundedRenameOfLe_M49027
public import P.EffectiveFormBoundMono_M63778
public import P.BoundedOfLift_M40037
public import P.AlgOfSizeMono_M34510
public import P.EffectiveFormBoundMono_M59876
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 a P) (hab : a ≤ b) :
    Bounded_1 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem height_polynomial_bound_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : height_polynomial_bound a q)
    (hab : a ≤ b) : height_polynomial_bound b q :=
  ⟨h.1.trans hab, fun k => effective_form_bound_mono (h.2 k) hab⟩

private theorem bounded_zero_1 {σ : Type} (b : ℕ) : Bounded_1 b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded_1]

private theorem degree_coeff_bound_variable {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded_1 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem bound_comp_injective {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : weighted_tuple_condition_1 s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : weighted_tuple_condition_1 S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, effective_form_bound_mono hb hsS, hz⟩

private def generic_point_degree_comparison {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem normalized_coeff_mem_sections {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (generic_point_degree_comparison f m j) := by
  unfold generic_point_degree_comparison
  split_ifs
  exacts [hf _, h0]

private theorem range_subset_range_extension {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (generic_point_degree_comparison f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [generic_point_degree_comparison]⟩

private theorem span_range_extend_family {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (generic_point_degree_comparison f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact normalized_coeff_mem_sections (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (range_subset_range_extension f hnm)

private theorem factorial_smul_mem_mono {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem triple_product_dvd_factorial {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem framed_cone_of_polynomial_bounds : framed_cone_of_lift_and_pair := by
  intro G G' hL hT h_loc_6447 g M s P hlo_168 hP
  have hG : Num_100 G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := hlo_168.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have h_le_5518 : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have h_le_2503 : card (Der_100 g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, h_loc_7251, hn₂⟩ := h_loc_6447 g M s P hlo_168 hP
  obtain ⟨c, hc, hcs, W, h_loc_9690, hW, D, h_loc_17854, hD⟩ := exists_weighted_frame_polynomials hG hT hP hlo_168
  obtain ⟨r, ch, hr, h_le_3899, h_le_8577, hch, h_ne_zero_1265, h_arg_4274, k₁, k₂, hk₁, hk₂⟩ :=
    frame_relation_of_rank_conditions P n₂ h_loc_7251.2.1 h_loc_7251.2.2.2.1 hn₂ σ₀ h_loc_7251.1 h_loc_7251.2.2.1
  obtain ⟨f₀, hf₀, h_arg_10964, h_arg_7457⟩ := exists_bounded_weighted_polynomials hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.two_pow_succ_le_of_scale_separation (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.mat_101 h2g h2g
  have finite_group_eq : card (Der_100 g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.mat_101 h2g h2g
  have ht : card (Der_100 g 2 → Der_100 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.pow_le_span_bounded_monomials (hG.up (i := 0) h_le_2503 (by norm_num)) finite_group_eq
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.le_iterate_of_growth 1 s)
  have h_le_3485 : G s + 1 ≤ G^[3] s := hG.up (hG.lev_100 (i := 1) le_rfl h1) (by norm_num)
  have h_le_7756 : 4 ^ g + card (Der_100 g 2 → Der_100 g M) * (G s + 1) ≤ G^[5] s :=
    hG.lev_100 (hG.up h4 (by norm_num)) (hG.mat_101 ht h_le_3485)
  set B := G^[5] s with h_arg_4920
  have hsB : s ≤ B := hG.le_iterate_of_growth 5 s
  have h2B : G^[2] s ≤ B := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_loc_4403 : ∀ f, Bounded_1 B (W f) := fun f => effective_form_bound_mono (h_loc_9690 f).2 h2B
  have h_loc_16078 : ∀ E, Bounded_1 B (D E) := fun E => effective_form_bound_mono (h_loc_17854 E).2 h2B
  have h_loc_19290 : ∀ k, Bounded_1 B (ch k) := fun k => effective_form_bound_mono (h_le_3899 k) h_le_7756
  set f := generic_point_degree_comparison f₀ B with h_arg_5757
  have hf : ∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.weighted_norm_mul_le e :=
    normalized_coeff_mem_sections (p := fun F => F ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 B F ∧ ∃ e, F.IsWeightedHomogeneous P.weighted_norm_mul_le e)
      ⟨Ideal.zero_mem _, bounded_zero_1 B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, effective_form_bound_mono (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have h_exists_135 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [h_arg_5757, span_range_extend_family f₀ h2B]
    exact factorial_smul_mem_mono h2B (h_arg_10964 F hF)
  obtain ⟨N₁, hN₁, h_arg_6001, h_loc_1568⟩ :=
    weighted_frame_evaluation_bound hG hT hP hsB hlo_168 hc W hW h_loc_4403 D hD h_loc_16078 ch hch h_loc_19290
  obtain ⟨Nf, h_loc_23878, h_arg_12800, hlo_133⟩ := rank_coefficient_bound hG hT hP hsB hlo_168 h_loc_7251 hc W hW h_loc_4403 D hD h_loc_16078 ch hch
    h_loc_19290 k₁ k₂ hk₁ hk₂ (h_le_8577 k₁) (h_le_8577 k₂)
  have h_loc_3787 : G^[7] B = G^[12] s := by rw [h_arg_4920, ← Function.iterate_add_apply]
  have h_loc_3245 : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have h_le_13 : G^[3] (G^[7] B) ≤ G' s := by
    rw [h_loc_3787, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, exists_chart_for_parameter_fiber, eqn, Δ, hm, h_mem_1469, h_loc_15054, h_loc_8800, hlo_136, hcd, h_arg_892, h_ne_zero_1281⟩ :=
    polynomial_level_family_bound hG hT hP hsB le_rfl h_le_13 hlo_168 f hf h_exists_135 hc W hW h_loc_4403 D hD h_loc_16078 ch hch h_loc_19290
      (fun f => (h_loc_9690 f).1) (fun E => (h_loc_17854 E).1) h_le_8577
  have het := frame_polynomial_growth_bound hG hT hP hsB hlo_168 hc W hW h_loc_4403 D hD h_loc_16078 ch hch h_loc_19290
    (fun f => (h_loc_9690 f).1) (fun E => (h_loc_17854 E).1) h_le_8577 (G^[7] B)! h_loc_3245
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have h_le_950 : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have complex_derivative_eq : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [h_loc_3787]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.lev_100 le_rfl le_rfl
    have h_le_3817 : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.lev_100 h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le h_le_3817 (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.mat_101 (hG.thousand_le_majorant s |>.trans' (by norm_num))
      (hG.up (hG.pow_le_span_bounded_monomials (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.lev_100 ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : WeightedFramePolynomials P :=
    { c := c, constant_coeff_pos_of_quadratic := hc, W := W, weighted_homogeneous_2 := fun f => (h_loc_9690 f).1, aeval_eq_smul := hW,
      D := D, weighted_homogeneous_1 := fun E => (h_loc_17854 E).1, aeval_eq_scalar_mul := hD,
      r := r, ch := ch, weighted_homogeneous := h_le_8577, exists_integer_weights := hch, ch_aeval_ne_zero := h_ne_zero_1265, inv_sqrt_one_add_sq_mem := h_arg_4274,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, exists_chart_for_parameter_fiber := exists_chart_for_parameter_fiber, eqn := eqn, Δ := Δ, section_mem_ring_of_prime_power_window := h_mem_1469, polynomial_family_spec := h_loc_15054, mul_right_compatibility := h_loc_8800,
      span := hlo_136, chart_coordinates_avoid_ideal := hcd, weighted_product_mem_radical := h_arg_892, etale := het,
      N₁ := N₁, initial_bound_pos := hN₁, mem_radical_span_of_basic_open_cover := h_loc_1568, Nf := Nf, final_bound_pos := h_loc_23878, fibre := hlo_133 }
  have hd : d.Sized_1 (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.lev_100 (i := 0) hs h_le_5518) (by norm_num)
    · have heq : (Sum.elim (fun l => period_fraction_map g (P.standard_monomial l)) (period_generator_1 g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => period_fraction_map g (P.standard_monomial l)) (period_scalar_of_rank_data_1 M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact bound_comp_injective hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact triple_product_dvd_factorial dvd_rfl (h_arg_6001.trans h_loc_3245) (h_arg_12800.trans h_loc_3245) complex_derivative_eq
    · exact ⟨fun f => effective_form_bound_mono (h_loc_9690 f).2 h_le_950, fun E => effective_form_bound_mono (h_loc_17854 E).2 h_le_950,
        fun k => effective_form_bound_mono (h_le_3899 k) (h_le_7756.trans (hL.le (i := 5) le_rfl (by norm_num))),
        degree_coeff_bound_variable (le_trans (by omega) hsS) _⟩
    · refine ⟨generic_point_degree_comparison f (G' s), normalized_coeff_mem_sections (p := fun F => F ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.weighted_norm_mul_le e)
          ⟨Ideal.zero_mem _, bounded_zero_1 _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, effective_form_bound_mono (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [span_range_extend_family f hBS]
        exact factorial_smul_mem_mono hBS (h_exists_135 F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := h_arg_7457 y
        refine ⟨q, hq, height_polynomial_bound_mono hqb h_le_950, ?_⟩
        rw [span_range_extend_family f hBS, h_arg_5757, span_range_extend_family f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨combine_arithmetic_bounds, n, Δ', hn, hΔ, hb, dif_105, commuting_matrix_polynomial_relation⟩ := h_ne_zero_1281 α
        exact ⟨fun i => range_subset_range_extension f hBS (combine_arithmetic_bounds i), n, Δ', hn, hΔ, hb, dif_105,
          normalized_coeff_mem_sections (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) commuting_matrix_polynomial_relation⟩
  exact WeightedFramePolynomials.exists_bounded_framed_cone d hd hlo_168

end w_arith.AbelianHeights_1.PolynomialRelations_11
